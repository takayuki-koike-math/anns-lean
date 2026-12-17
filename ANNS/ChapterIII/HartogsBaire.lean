module

public import ANNS.ChapterIII.HartogsBounded
public import Mathlib.Topology.Baire.LocallyCompactRegular

/-! # ANNS III.1.18. Baire's theorem supplies a bounded subcylinder -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000

namespace ANNS.ChapterIII.Hartogs

open Filter Set Metric
open scoped Topology NNReal Classical
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {U : Set E} {f : E → ℂ → ℂ} {r R M : ℝ}

/-- We can take the Baire step in the higher dimensional factor. No joint
continuity of f on any product has been assumed. -/
theorem baire_box {S : Set ℂ} (hU : IsOpen U) (hne : U.Nonempty) (hS : IsCompact S)
    (hh : ∀ w ∈ S, ContinuousOn (fun z ↦ f z w) U)
    (hv : ∀ z ∈ U, ContinuousOn (f z) S) :
    ∃ a ∈ U, ∃ δ : ℝ, 0 < δ ∧ ball a δ ⊆ U ∧
      ∃ C : ℝ, ∀ z ∈ ball a δ, ∀ w ∈ S, ‖f z w‖ ≤ C := by
  let _ := FiniteDimensional.proper ℂ E
  let _ := hU.baireSpace
  let _ := hne.to_subtype
  let F (n : ℕ) := {z : U | ∀ w : S, ‖f z.val w.val‖ ≤ (n : ℝ)}
  have hc (n : ℕ) : IsClosed (F n) := by
    rw [show F n = ⋂ w : S, {z : U | ‖f z.val w.val‖ ≤ (n : ℝ)} by
      unfold F;rw [Set.ofPred_forall]]
    exact isClosed_iInter fun w ↦ isClosed_le
      ((hh w.val w.property).domRestrict.norm) continuous_const
  have hu : ⋃ n, F n = univ := by
    refine eq_univ_of_forall fun z ↦ ?_
    obtain ⟨C,hC⟩ := hS.exists_bound_of_continuousOn (hv z.val z.property)
    obtain ⟨n,hn⟩ := exists_nat_gt C
    exact mem_iUnion.mpr ⟨n,fun w ↦ (hC _ w.property).trans hn.le⟩
  obtain ⟨n,a,ha⟩ := nonempty_interior_of_iUnion_of_closed hc hu
  obtain ⟨δ,hδ,hs⟩ := Metric.isOpen_iff.mp (hU.isOpenMap_subtypeVal _ isOpen_interior)
    a.val ⟨a,ha,rfl⟩
  have he (z) (hz : z ∈ ball a.val δ) : z ∈ U ∧ ∀ w ∈ S, ‖f z w‖ ≤ (n:ℝ) := by
    obtain ⟨x,hx,rfl⟩ := hs hz
    exact ⟨x.property,fun w hw ↦ (show x ∈ F n from interior_subset hx) ⟨w,hw⟩⟩
  exact ⟨a.val,a.property,δ,hδ,fun z hz ↦ (he z hz).1,n,fun z hz ↦ (he z hz).2⟩

end ANNS.ChapterIII.Hartogs
