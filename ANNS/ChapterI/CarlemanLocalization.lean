module

public import ANNS.ChapterI.CarlemanPrincipal

/-! # Smooth local coefficients suffice for the principal inequality

Both the coefficient matrix and the field are extended on a smaller neighborhood. Outside that neighborhood no equation or positivity is needed.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology MeasureTheory
open scoped ContDiff

namespace ANNS.Carleman
open Metric

variable {n : ℕ} {a : Mat n} {u v φ : Scalar n} {Y Z : Vec n} {x : X n}
variable {ι : Type*} [Fintype ι] {f : ι → Scalar n} {K H B s τ : ℝ}
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : F ≃L[ℝ] (ι → ℝ)) {g : X n → F}


omit [Fintype ι] in
theorem cut_vector {b : Scalar n} (hb : ContDiff ℝ ∞ b)
    (hg : ∀ y ∈ tsupport b,ContDiffAt ℝ ∞ g y) : ContDiff ℝ ∞ (fun y ↦ b y • g y) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases h : y ∈ tsupport b
  · exact hb.contDiffAt.smul (hg y h)
  refine (contDiffAt_const (c := (0:F))).congr_of_eventuallyEq ?_
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with z hz
  simp [hz]

theorem local_of_smooth_principal {U : Set (X n)} (ho : IsOpen U) (hx : x ∈ U)
    (ha : UniqueContinuation.RegularPrincipal (fun y i j ↦ a i j y) U)
    (hg : ContDiffOn ℝ ∞ g U) (hk : 0 < K)
    (h : ∀ y ∈ U,PrincipalBound a g K y) : LocalBound (parts e g) x := by
  obtain ⟨R,hR,hU⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hx)
  let b : ContDiffBump x := ⟨R/2,R,half_pos hR,half_lt_self hR⟩
  have hb : ContDiff ℝ ∞ (b : Scalar n) := b.contDiff
  have hc : tsupport (b : Scalar n) ⊆ U := b.tsupport_eq ▸ hU
  let A : Mat n := fun i j ↦ (b : Scalar n) * a i j
  let f := fun y ↦ b y • g y
  have hA : Regular A := by
    constructor
    · exact fun i j ↦ cut_smooth _ hb (fun y hy ↦
        (ha.1 i j y (hc hy)).contDiffAt (ho.mem_nhds (hc hy)))
    · intro i j
      funext y
      by_cases hby : b y = 0
      · simp [A,hby]
      · have hy := hc (subset_tsupport (b : Scalar n) hby)
        change b y * a i j y = b y * a j i y
        rw [show a i j y = a j i y from ha.2.1 y hy i j]
  have he : f =ᶠ[𝓝 x] g := by
    filter_upwards [b.eventuallyEq_one] with y hy
    simp [f,hy]
  have hp : Positive A x := by
    intro z hz
    have h' := ha.2.2 x hx z hz
    simp only [q,act,A,Pi.mul_apply,b.eventuallyEq_one.eq_of_nhds,Pi.one_apply,one_mul,Finset.sum_mul]
    simpa only [mul_right_comm] using h'
  have hf : ContDiff ℝ ∞ f := cut_vector hb (fun y hy ↦
    (hg y (hc hy)).contDiffAt (ho.mem_nhds (hc hy)))
  refine localBound_congr (g := parts e f) (local_of_principal e hA hp hf hk ?_)
    (fun j ↦ he.symm.fun_comp (proj e j))
  have he' : fderiv ℝ f =ᶠ[𝓝 x] fderiv ℝ g :=
    (eventually_eventually_nhds.mpr he).mono fun _ hy ↦ Filter.EventuallyEq.fderiv_eq hy
  filter_upwards [ho.mem_nhds hx,b.eventuallyEq_one,he,he',eventually_eventually_nhds.mpr he']
    with y hy hb' hy' hdy hdd
  have h₂ : fderiv ℝ (fderiv ℝ f) y = fderiv ℝ (fderiv ℝ g) y :=
    Filter.EventuallyEq.fderiv_eq hdd
  simpa only [PrincipalBound,UniqueContinuation.principal,A,Pi.mul_apply,hb',Pi.one_apply,
    one_mul,hy',hdy,h₂] using h y hy

end ANNS.Carleman
