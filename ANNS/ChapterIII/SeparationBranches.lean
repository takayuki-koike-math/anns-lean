module

public import ANNS.ChapterIII.MonomialSystemOne
public import ANNS.ChapterIII.ClosedSmoothLocus

/-! # ANNS III.2.71–72. Distinct coordinate labels give incomparable germs at a crossing -/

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

def seam (D : ι → Set R.space) (A : Finset ι) : Set R.space :=
  {z | ∃ i ∈ A, ∃ j ∈ A, i ≠ j ∧ z ∈ D i ∧ z ∈ D j}

theorem seam_subset : seam D A ⊆ selected D A := by
  rintro z ⟨i,hi,_,_,_,hz,_⟩
  exact ⟨i,hi,hz⟩

theorem incomparable (h : Boundary D) (hi : x ∈ D i) (hj : x ∈ D j) (e : i ≠ j) :
    ¬ setGerm R x (D i) ≤ setGerm R x (D j) := by
  intro hle
  obtain ⟨a⟩ := h.charts x
  have hn : a.slot ⟨i,hi⟩ ≠ a.slot ⟨j,hj⟩ := fun he =>
    e (congrArg Subtype.val (a.slot.injective he))
  obtain ⟨W,hw,ho,hx⟩ := mem_nhds_iff.mp (set_le.mp hle)
  have hp : a.p ∈ a.map.val.base ⁻¹' W := by
    change a.map.val.base a.p ∈ W
    rwa [a.here]
  obtain ⟨z,hz,he,hz'⟩ :=
    move_one a.p (ho.preimage a.map.val.base.hom.continuous) hp (a.slot ⟨j,hj⟩)
  have hz₁ : a.map.val.base z ∈ D i := by
    rw [a.on hi,hz' _ hn,a.zero]
    rfl
  exact he ((a.on hj z).mp (hw hz hz₁))

theorem covered (h : Boundary D) (hi : Branches.Irreducible R x (setGerm R x W))
    (hs : setGerm R x W ≤ setGerm R x (selected D A)) :
    ∃ i ∈ A, setGerm R x W ≤ setGerm R x (D i) := by
  induction A using Finset.induction_on with
  | empty =>
    have he : selected D ∅ = ∅ := by ext; simp [selected]
    rw [he] at hs
    exact (hi.2.1 (bot_unique hs)).elim
  | @insert i A _ ih =>
    rw [select_insert,set_union] at hs
    rcases hi.cover h.space (analytic_germ (h.analytic i) x)
        (analytic_germ (h.hypersurface A).2.1 x) hs with t|t
    · exact ⟨i,Finset.mem_insert_self _ _,t⟩
    obtain ⟨j,hj,hj'⟩ := ih t
    exact ⟨j,Finset.mem_insert_of_mem hj,hj'⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation
