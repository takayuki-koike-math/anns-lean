import ANNS.ChapterIII.HolomorphicMaps

noncomputable section

open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.ComplexGeometry
open scoped Manifold ContDiff Topology Classical

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Atlas X} {B : Atlas Y} {n m : ℕ}

open TopologicalSpace CategoryTheory CategoryTheory.Limits
open ANNS.ChapterII.Ringed

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096


variable {R T : LocRingSpC} {Ω : Opens (H n)} {Δ : Opens (H m)}

-- III.2.33
example (I : DefiningIdeal R) (J : DefiningIdeal T) (F : R ⟶ T) (h : I.Pulls J F) :
    ∃! f : I.object ⟶ J.object, f ≫ J.inclusionMap = I.inclusionMap ≫ F :=
  (I.induces_iff J F).mp h

-- Mini-Exercise III.2.34, including singular and nonreduced models
open LocalCoordinates

example (I : DefiningIdeal (model Ω)) (J : DefiningIdeal (model Δ))
    (f : I.object ⟶ J.object) (p : I.base) :
    ∃ V : Opens (model Ω).space, p.val ∈ V ∧
      ∃ F : (model Ω).restrict V ⟶ model Δ, Realizes I J f F :=
  mini_exercise_2_34 I J f p

example (h : IsComplexSpace R) (f g : R ⟶ model Δ)
    (e : ∀ i, pull f (coord Δ i) = pull g (coord Δ i)) : f = g :=
  morphism_ext f g h.noetherian e

-- III.2.35
example : CpxSp.inclusion.FullyFaithful := CpxSp.definition_2_35

open Atlas.DoublePoint

example : ℂ ≃ (doubleSpace ⟶ doubleSpace) := endEquiv

example : (scale 0).val.base = (scale 1).val.base ∧ scale 0 ≠ scale 1 :=
  ⟨same_base _ _,fun h ↦ zero_ne_one ((example_2_35 0 1).2.2.2.mp h)⟩

-- III.2.36
example (h : IsComplexSpace R) (J : DefiningIdeal R) (hj : J.IsCoherent) :
    IsComplexSpace J.object ∧ Coherence.CoherentRing (structureSheaf J.object) :=
  ⟨(proposition_2_36 h).2 J hj,(proposition_2_36_ii h J hj).2.1⟩
