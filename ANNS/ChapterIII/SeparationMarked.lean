module

public import ANNS.ChapterIII.SeparationRestriction

/-! # ANNS III.2.71–72. Tracking the full preimage of the original singular set -/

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

theorem seam_over (h : Boundary D) (A C : Finset ι) (π : T ⟶ R) :
    seam (upstairs π D C) (carried A) ⊆ π.val.base ⁻¹' seam D A := by
  rintro z ⟨i,hi,j,hj,he,h₁,h₂⟩
  obtain ⟨i,hi',rfl⟩ := mem_carried.mp hi
  obtain ⟨j,hj',rfl⟩ := mem_carried.mp hj
  exact ⟨i,hi',j,hj',fun e => he (congrArg some e),h.old h₁,h.old h₂⟩

theorem seam_off (h : Boundary D) (hy : π.val.base y ∉ stratum D C)
    (hz : π.val.base y ∈ seam D A) : y ∈ seam (upstairs π D C) (carried A) := by
  obtain ⟨i,hi,j,hj,he,h₁,h₂⟩ := hz
  exact ⟨some i,some_carried.mpr hi,some j,some_carried.mpr hj,fun e => he (Option.some.inj e),
    (strict_off π (h.closed i) hy).mpr h₁,(strict_off π (h.closed j) hy).mpr h₂⟩

/-- Mark the singular set and every noncomponent label. Initially all
labels are components. After one step the exceptional divisor is marked. -/
def marks (D : ι → Set R.space) (A : Finset ι) : Set R.space :=
  seam D A ∪ {x | ∃ i, i ∉ A ∧ x ∈ D i}

def marked (D : ι → Set R.space) (A : Finset ι) : Set (unionSpace D A).space :=
  (embed D A).val.base ⁻¹' marks D A

theorem marks_eq (h : Boundary D) (hc : C ⊆ A) (hn : 2 ≤ C.card) (π : T ⟶ R) :
    π.val.base ⁻¹' marks D A = marks (upstairs π D C) (carried A) := by
  ext z
  constructor
  · intro hz
    by_cases he : π.val.base z ∈ stratum D C
    · exact Or.inr ⟨none,none_carried,he⟩
    rcases hz with t|⟨i,hi,t⟩
    · exact Or.inl (seam_off h he t)
    exact Or.inr ⟨some i,fun e => hi (some_carried.mp e),
      (strict_off π (h.closed i) he).mpr t⟩
  rintro (hz | ⟨_|i,hi,t⟩)
  · exact Or.inl (seam_over h A C π hz)
  · exact Or.inl (stratum_seam hc hn t)
  exact Or.inr ⟨i,fun e => hi (some_carried.mpr e),h.old t⟩

theorem initial [Fintype ι] (h : Boundary D) :
    marked D Finset.univ = singular (unionSpace D Finset.univ) := by
  rw [singular_eq h,marked,marks]
  simp

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation
