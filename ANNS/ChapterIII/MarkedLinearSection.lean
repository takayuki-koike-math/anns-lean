module

public import ANNS.ChapterIII.MarkedSectionIdeal
public import ANNS.ChapterIII.SurfaceParametersPull

/-! # ANNS III.2.71–72. Realizing any prescribed first-order germ of a finite ideal near its base point -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2250000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC} {n m : ℕ}
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
open PointBlowup ANNS.ChapterIII.ComplexTangent
open QuotientCoherence (germAt germAt_res)
open LocalCoordinates IsLocalRing
open scoped nonZeroDivisors
attribute [local instance] OpenLift.incl_open
variable {Ω : Opens (H m)} {Δ : Opens (H n)}
    {x : R.space} {y : T.space} {U V : Opens R.space}

open ANNS.ChapterIII.Coherence
variable {I : DefiningIdeal R}

open Atlas ChartModel
variable {Z : Set R.space} {r : ℕ}

open AnalyticGeometry.Codimension Crossings

open StrictBlowup
open RegularCenter
open Along
attribute [local instance] IdentityGluing.Square.immersion
variable {π : T ⟶ R} {ρ : S ⟶ T}
variable {J F : DefiningIdeal R} {d k : ℕ} {ι σ : Type}

open SurfaceDescent.Curve
open scoped ENat
variable {p : Ω}

variable {A B C H₁ : FiniteIdeal R} {D E F₁ : FiniteIdeal T} {G : FiniteIdeal S}
variable {h : IsComplexManifold R} {b : Stage π Z}

theorem MaximalOrder.nonzero (e : MaximalOrder I n) (x : R.space) : I.atPoint x ≠ ⊥ :=
  fun g => e x (show I.atPoint x ≤ _ ^ (n+1) from g.le.trans bot_le)

theorem MaximalOrder.dense (e : MaximalOrder I n) (h : IsComplexManifold R)
    (u : LocallyFinitelyGenerated I.asModule) : Dense I.supportᶜ := by
  have w : NonzeroOnComponents I := fun x => ⟨x,mem_connectedComponent,e.nonzero x⟩
  exact w.dense h u

theorem simple_of_principal (h : IsComplexManifold R) (e : MaximalOrder A.ideal 1)
    (g : ∀ x, (A.atPoint x).IsPrincipal) : SimpleEquation A :=
  ⟨invertible_of_principal_stalks h A.finite (e.dense h A.finite) g,e⟩

theorem simple_near (h : IsComplexManifold R) (e : x ∉ locus A.ideal 2)
    (g : ∀ x, (A.atPoint x).IsPrincipal) :
    ∃ V : Opens R.space, x ∈ V ∧ SimpleEquation (A.pull (inclusion R V)) := by
  let V : Opens R.space :=
    ⟨(locus A.ideal 2)ᶜ,(analytic_closed (analytic_locus h A.finite 2)).isOpen_compl⟩
  refine ⟨V,e,simple_of_principal (example_2_3_open h V) ?_ ?_⟩
  · exact (MaximalOrder.restrict_iff V).mpr (Subset.rfl)
  · intro y
    exact principal_extended _ _ (g _)

theorem realize_linear (h : IsComplexManifold R) {z : LocalRing R x}
    (e : z ∈ A.atPoint x) (hz : z ∉ maximalIdeal (LocalRing R x) ^ 2) :
    ∃ (T : LocRingSpC) (i : T ⟶ R), LocallyRingedSpace.IsOpenImmersion i.val ∧
      ∃ (B : FiniteIdeal T) (y : T.space) (hy : i.val.base y = x), SimpleEquation B ∧
        B ≤ A.pull i ∧ B.atPoint y = Ideal.map (Pullback.sharp i y)
          (Ideal.span {cast (congrArg (LocalRing R) hy.symm) z}) := by
  obtain ⟨U,hu,s,hs,rfl⟩ := (A.ideal.mem_atPoint z).mp e
  let p : U := ⟨x,hu⟩
  let j := inclusion R U
  let D := FiniteIdeal.generate (R := R) s
  have he : p ∉ locus D.ideal 2 := by
    change ¬ D.atPoint p ≤ _ ^ 2
    rw [show D = FiniteIdeal.generate (R := R) s from rfl,FiniteIdeal.generate_at,
      Ideal.span_singleton_le_iff_mem]
    exact map_linear (openStalk j p).bijective hz
  obtain ⟨V,hv,t⟩ := simple_near (example_2_3_open h U) he (FiniteIdeal.principal_generate s)
  let k := inclusion (R.restrict U) V
  have hj : LocallyRingedSpace.IsOpenImmersion (k ≫ j).val :=
    inferInstanceAs (LocallyRingedSpace.IsOpenImmersion (k.val ≫ j.val))
  refine ⟨_,k ≫ j,hj,D.pull k,⟨p,hv⟩,rfl,t,?_,?_⟩
  · rw [FiniteIdeal.pull_comp]
    exact FiniteIdeal.pull_le k (FiniteIdeal.generate_le hs)
  rw [FiniteIdeal.pull_at,Pullback.sharp_comp,← Ideal.map_map]
  exact congrArg (Ideal.map (Pullback.sharp k ⟨p,hv⟩)) (by
    rw [Ideal.map_span,image_singleton]
    exact FiniteIdeal.generate_at s p)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
