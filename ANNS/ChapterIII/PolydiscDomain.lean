module

public import ANNS.ChapterIII.HardySup

/-! # ANNS III.1.23. Open polydiscs and smaller compact polydiscs -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 250000

namespace ANNS.ChapterIII.PowerSeries

open Filter Set Metric
open scoped Topology NNReal Classical

open Hardy
variable {ι : Type} [Fintype ι]

def polydisc (R : ι → ℝ) : Set (W ι) := {x | ∀ i, ‖x i‖ < R i}
def closedPolydisc (R : ι → ℝ) : Set (W ι) := {x | ∀ i, ‖x i‖ ≤ R i}
def positivePoint (R : ι → ℝ) : W ι := WithLp.toLp 2 fun i ↦ (R i : ℂ)

variable {D : Set (W ι)} {x : W ι} {R s : ι → ℝ}

theorem norm_positivePoint (hR : ∀ i, 0 ≤ R i) (i : ι) :
    ‖positivePoint R i‖ = R i := by
  change ‖(R i : ℂ)‖ = R i
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hR i)]

theorem polydisc_open (R : ι → ℝ) : IsOpen (polydisc R) := by
  rw [polydisc,ofPred_forall]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_lt (by fun_prop) continuous_const

theorem closedPolydisc_compact (R : ι → ℝ) : IsCompact (closedPolydisc R) := by
  let L := EuclideanSpace.equiv ι ℂ
  have hh := isCompact_pi_infinite (fun i ↦ isCompact_closedBall (0 : ℂ) (R i))
  have he : closedPolydisc R = L.symm '' {x : ι → ℂ | ∀ i, x i ∈ closedBall 0 (R i)} := by
    ext x
    rw [Set.mem_image]
    constructor
    · exact fun hx ↦ ⟨L x,fun i ↦ by rw [mem_closedBall,dist_zero_right]; exact hx i,
        L.symm_apply_apply x⟩
    · rintro ⟨y,hy,rfl⟩ i
      exact (dist_zero_right (y i)) ▸ (show dist (y i) 0 ≤ R i from hy i)
  rw [he]
  exact hh.image L.symm.continuous

theorem smaller (hs : ∀ i, s i < R i) : closedPolydisc s ⊆ polydisc R :=
  fun _ hx i ↦ lt_of_le_of_lt (hx i) (hs i)

theorem smul_mem_closedPolydisc (hx : x ∈ closedPolydisc R) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    z • x ∈ closedPolydisc R := by
  intro i
  change ‖z * x i‖ ≤ R i
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans (hx i)

/-- Stability under shrinking any coordinate and changing its argument. -/
def Solid (D : Set (W ι)) : Prop :=
  ∀ x ∈ D, ∀ y : W ι, (∀ i, ‖y i‖ ≤ ‖x i‖) → y ∈ D

theorem solid_polydisc (R : ι → ℝ) : Solid (polydisc R) :=
  fun _ hx _ hy i ↦ lt_of_le_of_lt (hy i) (hx i)

theorem solid_ball (r : ℝ) : Solid (ball (0 : W ι) r) := by
  intro x hx y hy
  rw [mem_ball,dist_zero_right] at hx ⊢
  refine lt_of_le_of_lt ?_ hx
  rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
  exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦
    pow_le_pow_left₀ (norm_nonneg _) (hy i) 2)

theorem exists_box (ho : IsOpen D) (hD : Solid D) (hx : x ∈ D) :
    ∃ R : ι → ℝ, x ∈ polydisc R ∧ closedPolydisc R ⊆ D := by
  let R (t : ℝ) (i : ι) := ‖x i‖ + t
  have hc : Continuous (fun t ↦ positivePoint (R t)) := by
    unfold positivePoint R
    fun_prop
  have h0 : positivePoint (R 0) ∈ D := by
    refine hD x hx _ fun i ↦ ?_
    rw [norm_positivePoint (by simp [R] : ∀ j, 0 ≤ R 0 j)]
    simp [R]
  obtain ⟨t,ht,h⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    ((hc.continuousWithinAt (x := 0) (s := Ioi 0)).eventually (ho.eventually_mem h0))).exists
  refine ⟨R t,fun i ↦ lt_add_of_pos_right _ ht,fun y hy ↦ hD _ h y fun i ↦ ?_⟩
  rw [norm_positivePoint (show ∀ j, 0 ≤ R t j from fun _ ↦ add_nonneg (norm_nonneg _) ht.le)]
  exact hy i

end ANNS.ChapterIII.PowerSeries
