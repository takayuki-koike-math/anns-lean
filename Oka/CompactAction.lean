module

public import Oka.CompactGauge
public import Oka.MontelDisks
public import Oka.GrauertMatrix

/-! Continuity of scalar multiplication implies the compact-set bounds on a null family used for normal summation. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Montel
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein AnalyticSheaf Transfer Metric Summation
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {U V W T : Opens Y} {p : Y}
variable {H : Type} [AddCommGroup H] [TopologicalSpace H] [Module (Coeff B.R W) H]


def UniformNull (B : Functions Y) {W : Opens Y} (a : ℕ → Coeff B.R W) : Prop :=
  ∀ K : Compacts W, Tendsto (fun n => samples B W (a n) K) atTop (𝓝 0)

structure Action (sm : Smooth B) (D : Probes H) : Prop where
  scalar : ∀ i (r : ℝ) (x : H), 0 ≤ r →
    ‖D.j (Compact.scalar sm W r • x) i‖ = r * ‖D.j x i‖
  joint : ∀ (a : ℕ → Coeff B.R W) (x : ℕ → H) (z : H), UniformNull B a →
    Tendsto x atTop (𝓝 z) → Tendsto (fun n => a n • x n) atTop (𝓝 0)

theorem scale_norm (sm : Smooth B) (a : Coeff B.R W) (r : ℝ) (hr : 0 ≤ r)
    {K L : Compacts W} (h : (K : Set W) ⊆ L) :
    ‖samples B W (Compact.scalar sm W r * a) K‖ ≤ r * ‖samples B W a L‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro x
  change ‖B.ev x.val (Compact.scalar sm W r * a)‖ ≤ _
  rw [map_mul,norm_mul,Compact.ev_scalar,Complex.norm_real,Real.norm_of_nonneg hr]
  exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm (samples B W a L)
    ⟨x.val,h x.property⟩) hr

theorem Action.bounded [LocallyCompactSpace Y] [SecondCountableTopology Y]
    [FirstCountableTopology H] {sm : Smooth B} {D : Probes H} (h : Action (W := W) sm D)
    {t : ℕ → H} (ht : Tendsto t atTop (𝓝 0)) :
    Bounded D (Gauge.mult t) (gauge (sm W).some) := by
  let _ := W.isOpen.locallyCompactSpace
  let C := CompactExhaustion.choice W
  let K (n : ℕ) : Compacts W := ⟨C n,C.isCompact n⟩
  intro i
  by_contra hn
  push Not at hn
  have bad (n : ℕ) : ∃ (k : ℕ) (a : Coeff B.R W),
      ‖samples B W a (K n)‖ * ((n:ℝ)+1) < ‖D.j (a • t k) i‖ :=
    hn (K n) ((n:ℝ)+1) (by positivity)
  choose k a ha using bad
  let r (n : ℕ) := ‖D.j (a n • t (k n)) i‖
  have hr (n : ℕ) : 0 < r n :=
    lt_of_le_of_lt (mul_nonneg (norm_nonneg _) (by positivity)) (ha n)
  let b (n : ℕ) := Compact.scalar sm W (r n)⁻¹ * a n
  have hb : UniformNull B b := by
    intro L
    obtain ⟨m,hm⟩ := C.exists_superset_of_isCompact L.isCompact
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (Eventually.of_forall fun _ => norm_nonneg _)
    filter_upwards [eventually_ge_atTop m] with n hmn
    apply (scale_norm sm (a n) (r n)⁻¹ (inv_pos.mpr (hr n)).le
      (L := K n) (K := L) (hm.trans (C.subset hmn))).trans
    rw [inv_mul_le_iff₀ (hr n),← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
    exact (ha n).le
  obtain ⟨z,_,φ,hφ,eq⟩ := ht.isCompact_insert_range.tendsto_subseq
    (x := t ∘ k) (fun j => Or.inr (mem_range_self _))
  have h0 := h.joint (b ∘ φ) _ z (fun L => (hb L).comp hφ.tendsto_atTop) eq
  have h' : Continuous (fun w => D.j w i) :=
    (continuous_apply i).comp D.emb.continuous
  have he := (h'.tendsto _).comp h0
  obtain ⟨n,hn⟩ := (he.norm.eventually (gt_mem_nhds
    (show ‖D.j 0 i‖ < 1 by simp))).exists
  change ‖D.j (b (φ n) • t (k (φ n))) i‖ < 1 at hn
  rw [show b (φ n) = _ * _ from rfl,mul_smul,h.scalar _ _ _ (inv_pos.mpr (hr _)).le,
    inv_mul_cancel₀ (hr (φ n)).ne'] at hn
  exact (lt_irrefl 1) hn

end Oka.Grauert.Montel
