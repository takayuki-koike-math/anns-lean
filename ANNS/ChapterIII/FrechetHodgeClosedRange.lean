module

public import ANNS.ChapterIII.FrechetProjectionContinuous
public import ANNS.ChapterI.FrechetClosedRange

/-! # ANNS III.2.120. Closed ranges from cohomological finiteness and exactness of the transposed differential -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

set_option maxHeartbeats 1000000
namespace ANNS.ChapterIII.FrechetHodge
open Topology Filter Set Function NonnegativeCohomology DolbeaultQuotient
open scoped InnerProductSpace Classical
set_option maxRecDepth 4096

variable (C : ComplexData) (q : ℕ)

variable (hf : FiniteCohomology C)
include hf

theorem t2 : T2Space (Coho C q) := by
  cases q with
  | zero => exact t2_zero _ _
  | succ q =>
    let : FiniteDimensional ℂ (TopologicalCohomology.Cohomology
      (C.d q) (C.d (q+1)) (C.dSq q)) := hf (q+1)
    exact TopologicalCohomology.finite_cohomology_t2 _ _ _

theorem closed : IsClosed ((C.d q).range : Set (F C (q+1))) :=
  (t2_succ C.d C.dSq q).mp (t2 C (q+1) hf)

theorem transpose (L : F C q →L[ℂ] ℂ) (hL : ∀ u : F C q,C.d q u = 0 → L u = 0) :
    ∃ M : F C (q+1) →L[ℂ] ℂ, ∀ u,M (C.d q u) = L u := by
  let f := C.d q
  let e := ANNS.Frechet.closedRangeEquiv f (closed C q hf)
  have ho : IsOpenMap f.rangeRestrict := by
    have he : e ∘ f.ker.mkQ = f.rangeRestrict := rfl
    rw [← he]
    exact e.isOpenMap.comp f.ker.isOpenQuotientMap_mkQ.isOpenMap
  have ha : L ∈ ANNS.DualPair.weakAnnihilator f.ker := hL
  rw [← ANNS.Frechet.transpose_range_eq_annihilator_of_open f ho] at ha
  obtain ⟨S,hS⟩ := ha
  exact ⟨S,fun u ↦ DFunLike.congr_fun hS u⟩

end ANNS.ChapterIII.FrechetHodge
