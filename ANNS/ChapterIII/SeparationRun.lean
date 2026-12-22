module

public import ANNS.ChapterIII.SeparationPairs
public import ANNS.ChapterIII.SequenceOver

/-! # ANNS III.2.71–72. A finite chain whose centers are in the current singular locus -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2030000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation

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
open Adapted OpenRestriction
open StrictBlowup.Product
attribute [local instance] Form.immersion IdentityGluing.Square.immersion
variable {π : T ⟶ R} {ρ : S ⟶ L}


open RegularCenter
variable {ι σ : Type} {D : ι → Set R.space} {C : Finset ι}

attribute [local instance] Axes.immersion

open Branches Reduction
variable {A B : Finset ι} {i j : ι} {W : Set R.space}

/-- The length counts actual blow-ups only. At each step the center
is nonempty and contained in the singular set at that step. -/
inductive Run : {R T : LocRingSpC} → (T ⟶ R) → ℕ → Prop
  | stop {R : LocRingSpC} (h : IsComplexManifold R) : Run (𝟙 R) 0
  | step {R T S : LocRingSpC} {f : T ⟶ R} {g : S ⟶ T} {Z : Set R.space} {n : ℕ}
      (a : Stage f Z) (hn : Z.Nonempty) (hz : Z ⊆ singular R)
      (hs : singular T ⊆ f.val.base ⁻¹' singular R) (t : Run g n) : Run (g ≫ f) (n+1)

theorem Run.smooth (r : Run π n) : IsComplexManifold T := by
  induction r with
  | stop h => exact h
  | step _ _ _ _ _ ih => exact ih

theorem Run.steps (r : Run π n) : Steps π (singular R) n := by
  induction r with
  | stop h => exact .identity (example_2_31_i h) (Components.manifold_reduced h) _
  | @step R T S f g Z n a _ hz hs _ ih =>
    rw [Nat.add_comm n 1]
    exact (Steps.single a hz).comp (ih.enlarge hs)

theorem Run.over (r : Run π n) (h : IsComplexSpace R) (hr : Reduced R) :
    Over π (singular R) :=
  r.steps.over (SingularLocus.analytic h) (by
    simpa only [Reduction.singular_eq,compl_compl] using SingularLocus.dense h hr)

theorem pair_center (h : Boundary D) (hp : (i,j) ∈ pending (faces D) A) :
    (center D A {i,j}).Nonempty := by
  obtain ⟨hi,hj,_,b,⟨x,rfl⟩,h₁,h₂⟩ := hp
  obtain ⟨p,he⟩ := (embed_range h A).ge (show x ∈ selected D A from ⟨i,hi,h₁⟩)
  refine ⟨p,?_⟩
  change (embed D A).val.base p ∈ stratum D {i,j}
  rw [he]
  intro k hk
  simp only [Finset.mem_insert,Finset.mem_singleton] at hk
  rcases hk with rfl | rfl
  · exact h₁
  exact h₂

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation
