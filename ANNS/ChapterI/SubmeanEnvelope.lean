module

public import ANNS.ChapterI.SubmeanMaximum

/-! # Continuous majorants of upper semicontinuous boundary functions
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
open Set Function Topology Filter
open scoped Classical

namespace ANNS.OneVariable

open InnerProductSpace MeasureTheory Real Metric
open scoped Topology
variable {U : Set ℂ} {u : ℂ → WithBot ℝ} {v : ℂ → ℝ} {c z w : ℂ} {r b R : ℝ}

variable {K : Set ℂ} {M : ℝ}

def majorant (K : Set ℂ) (v : ℂ → ℝ) (n : ℕ) (x : ℂ) : ℝ :=
  ⨆ y : K, v y - n * dist x y

theorem majorant_le (hK : K.Nonempty) {n : ℕ} {x : ℂ} {a : ℝ}
    (h : ∀ y ∈ K, v y - n * dist x y ≤ a) : majorant K v n x ≤ a := by
  let : Nonempty K := hK.to_subtype
  exact ciSup_le (fun y ↦ h y y.property)

theorem majorant_upper (hK : K.Nonempty) (h : ∀ y ∈ K,v y ≤ M) (n : ℕ) (x : ℂ) :
    majorant K v n x ≤ M :=
  majorant_le hK (fun y hy ↦ (sub_le_self _ (by positivity)).trans (h _ hy))

theorem majorant_ge (h : ∀ y ∈ K,v y ≤ M) (n : ℕ) (x : ℂ) {y : ℂ} (hy : y ∈ K) :
    v y - n * dist x y ≤ majorant K v n x := by
  have hb : BddAbove (range fun y : K ↦ v y - n * dist x y) :=
    ⟨M,by rintro _ ⟨y,rfl⟩;exact (sub_le_self _ (by positivity)).trans (h _ y.property)⟩
  exact le_ciSup hb (⟨y,hy⟩ : K)

theorem majorant_point (h : ∀ y ∈ K,v y ≤ M) (n : ℕ) {x : ℂ} (hx : x ∈ K) :
    v x ≤ majorant K v n x := by simpa using majorant_ge h n x hx

theorem majorant_continuous (hK : K.Nonempty) (h : ∀ y ∈ K,v y ≤ M) (n : ℕ) :
    Continuous (majorant K v n) := by
  have lo (x z : ℂ) : majorant K v n x ≤ majorant K v n z + n * dist x z := by
    apply majorant_le hK
    intro y hy
    have H := mul_le_mul_of_nonneg_left (dist_triangle z x y) (Nat.cast_nonneg (α := ℝ) n)
    rw [dist_comm z x] at H
    linarith [majorant_ge h n z hy]
  apply LipschitzWith.continuous (K := n)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,abs_le]
  push_cast
  have h' := lo y x
  rw [dist_comm y x] at h'
  constructor <;> linarith [lo x y]

theorem majorant_limit (hv : UpperSemicontinuousOn v K) (h : ∀ y ∈ K,v y ≤ M)
    {x : ℂ} (hx : x ∈ K) : Tendsto (fun n ↦ majorant K v n x) atTop (𝓝 (v x)) := by
  apply tendsto_order.mpr
  refine ⟨fun a ha ↦ Eventually.of_forall fun n ↦ ha.trans_le (majorant_point h n hx),?_⟩
  intro a ha
  obtain ⟨c,hc,hc'⟩ := exists_between ha
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhdsWithin_iff.mp (hv x hx _ hc)
  obtain ⟨N,hN⟩ := exists_nat_gt ((M-c) / δ)
  filter_upwards [eventually_ge_atTop N] with n hn
  refine lt_of_le_of_lt (majorant_le ⟨x,hx⟩ ?_) hc'
  intro y hy
  rcases lt_or_ge (dist x y) δ with e|e
  · exact (sub_le_self _ (by positivity)).trans
      (le_of_lt (show v y < c from hd ⟨by rwa [mem_ball,dist_comm],hy⟩))
  · have en := mul_le_mul (show (N : ℝ) ≤ n by exact_mod_cast hn) e hδ.le
      (Nat.cast_nonneg n)
    linarith [(div_lt_iff₀ hδ).mp hN,h y hy]

end ANNS.OneVariable
