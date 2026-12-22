module

public import ANNS.ChapterIII.PerezContactCap

/-! # ANNS III.3.24. Joint continuity across the compactum. -/

@[expose] public section
noncomputable section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical ENNReal
namespace ANNS.ChapterIII.Dynamics.Perez

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

variable {f h : OpenPartialHomeomorph ℂ ℂ} {U K V : Set ℂ} {θ R r s : ℝ}
    {φ H G : ℂ → ℂ} {x z w : ℂ}

namespace DiscCollar

variable {X : Type*} [TopologicalSpace X] {p : X} {g : X → ℂ} {b : X → ℝ}

theorem cap_cont (d : ContinuousAt g p) (c : ContinuousAt b p) (e : 1 < ‖g p‖) :
    ContinuousAt (fun y => cap (b y) (g y)) p := by
  have ct : ContinuousAt (fun y => min (b y) ‖g y‖) p := by fun_prop
  exact (ct.div d.norm (zero_lt_one.trans e).ne').smul d

/-- Every point of K has a neighborhood fixed throughout a time interval.
Only the open annulus is used for the inverse-coordinate formula. -/
theorem trim_cont (a : Param K h R) (ck : IsClosed K)
    (d : ContinuousAt g p) (c : ContinuousAt b p) (u : 1 < b p)
    (e : g p ∈ domain K h R) :
    ContinuousAt (fun y => trim K h (b y) (g y)) p := by
  by_cases k : g p ∈ K
  · obtain ⟨t,ht,hl⟩ := exists_between (lt_min a.radius u)
    have nb : ∀ᶠ y in 𝓝 p, g y ∈ domain K h t :=
      d.eventually (mem_interior_iff_mem_nhds.mp (a.inside t ht k))
    have hb : ∀ᶠ y in 𝓝 p, t < b y :=
      continuousAt_const.eventually_lt c (lt_min_iff.mp hl).2
    apply d.congr_of_eventuallyEq
    filter_upwards [nb,hb] with y hy hy'
    exact trim_id a (lt_min_iff.mp hl).1.le hy'.le hy
  obtain ⟨ht,hs⟩ := a.outside e k
  have ci := (h.continuousAt_symm ht).comp d
  have cc := cap_cont ci c hs.1
  have hc := (h.continuousAt (a.source (cap_ring u hs))).comp_of_eq cc rfl
  apply hc.congr_of_eventuallyEq
  filter_upwards [d.eventually (ck.isOpen_compl.mem_nhds k)] with y hy
  exact ite_eq_right hy

theorem global_mem (ex : Exterior K h) (x : ℂ) :
    ∃ R : ℝ, 1 < R ∧ x ∈ domain K h R := by
  by_cases e : x ∈ K
  · exact ⟨2,one_lt_two,Or.inl e⟩
  have t := ex.inverse_outside e
  exact ⟨‖h.symm x‖+1,by linarith,Or.inr
    ⟨_,⟨t,lt_add_one _⟩,h.right_inv (by rwa [ex.target])⟩⟩

theorem global_cont (ex : Exterior K h) (k : IsCompact K) (l : 1 < s) :
    Continuous (trim K h s) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨R,rR,hx⟩ := global_mem ex x
  exact trim_cont (exterior_param ex k rR) k.isClosed continuousAt_id
    continuousAt_const l hx

theorem global_into (ex : Exterior K h) (k : IsCompact K) (l : 1 < s) (b : s < r)
    (x : ℂ) : trim K h s x ∈ domain K h r := by
  obtain ⟨R,rR,hx⟩ := global_mem ex x
  exact trim_into (exterior_param ex k rR) l b hx

end DiscCollar

end ANNS.ChapterIII.Dynamics.Perez
