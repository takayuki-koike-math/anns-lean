module

public import ANNS.ChapterIII.MarkedThresholdOrder

/-! # ANNS III.2.71–72. A single labelled monomial and its order locus -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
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

open SurfaceDescent Monomial
namespace Threshold
variable {D : ι → Set R.space} {C : Finset ι} {u : ι → ℕ} {i : ι}
    {A : FiniteIdeal R} {E : Faces ι}
variable [Fintype ι]

def single (h : Boundary D) (u : ι → ℕ) : FiniteIdeal R :=
  ⟨Monomial.ideal D (fun _ : Unit => u),(h.ideal_coherent _).1⟩

theorem stalk (h : Boundary D) (u : ι → ℕ) (x : R.space) :
    (single h u).atPoint x = term D x u := by
  have e := h.presentation (fun _ : Unit => u) x
  rw [iSup_const] at e
  exact e

theorem dense (h : Boundary D) (u : ι → ℕ) : Dense (single h u).ideal.supportᶜ :=
  h.system_dense (fun _ : Unit => u)

theorem single_order (h : Boundary D) (u : ι → ℕ) (x : R.space) :
    HasOrder ((single h u).atPoint x) (∑ i ∈ active D x, u i) := by
  rw [stalk]
  exact order_term h x u

theorem test (h : Boundary D) (u : ι → ℕ) (x : R.space) (m : ℕ) :
    x ∈ locus (single h u).ideal m ↔ m ≤ ∑ i ∈ active D x, u i := by
  have w := single_order h u x
  constructor
  · intro hx
    by_contra! e
    exact w.sharp ((show (single h u).atPoint x ≤ _ ^ m from hx).trans (Ideal.pow_le_pow_right e))
  exact fun e => w.bound.trans (Ideal.pow_le_pow_right e)

theorem high (h : Boundary D) (v : m ≤ ∑ i ∈ C, u i) :
    stratum D C ⊆ locus (single h u).ideal m := by
  intro x hx
  have s : C ⊆ active D x := by
    change (C : Set ι) ⊆ (active D x : Set ι)
    rw [active_eq]
    exact mem_stratum.mp hx
  exact (test h u x m).mpr (v.trans (Finset.sum_le_sum_of_subset s))

theorem along (h : Boundary D) (hc : C.Nonempty) (v : m ≤ ∑ i ∈ C, u i) :
    AlongCenter (single h u).ideal (stratum D C) m :=
  (centre_iff h.manifold (single h u).finite (h.regular hc).1).mpr (high h v)

theorem empty (h : Boundary D) (a : faces D ⊆ E) (v : Below E u m) :
    locus (single h u).ideal m = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  exact (v _ (a (mem_range_self x)) _ (active_eq D x).le).not_ge ((test h u x m).mp hx)

end Threshold

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
