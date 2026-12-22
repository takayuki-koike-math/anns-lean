module

public import ANNS.ChapterIII.KazamaWild

/-! # ANNS III.2.203. The Euler derivative on holomorphic functions with the compact-open topology -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 987000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama.Euler

set_option backward.defeqAttrib.useBackward true
open Set Filter Function Metric ANNS Topology
open scoped Topology UniformConvergence
variable {u z : ℂ} {θ : ℝ} {n : ℕ} {U : Opens ℂ}

def writeFn (f : Space U) := extend (values U f)

theorem loc_uniform (f : Space U) :
    TendstoLocallyUniformlyOn writeFn (writeFn f) (𝓝 f) U := by
  refine (tendstoLocallyUniformlyOn_iff_forall_isCompact U.isOpen).mpr ?_
  intro K hK hk
  have j : IsCompact ((Subtype.val : U → ℂ) ⁻¹' K) := by
    rw [IsEmbedding.subtypeVal.isCompact_iff,image_preimage_eq_inter_range,
      Subtype.range_coe,inter_eq_self_of_subset_left hK]
    exact hk
  have m := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp
    ((values U).continuous.tendsto f) _ j
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp m ε hε] with g hg
  intro t ht
  unfold writeFn
  rw [extend_eq _ (hK ht),extend_eq _ (hK ht)]
  exact hg ⟨t,hK ht⟩ ht

theorem D_at (f : Space U) (x : U) : HasDerivAt (writeFn f) (deriv (writeFn f) x) x.val :=
  ((analytic f) _ x.property).differentiableAt.hasDerivAt

def atPoint (x : U) : Space U →L[ℂ] ℂ where
  toFun f := x.val * deriv (writeFn f) x.val
  map_add' f g := by
    have e : writeFn (f+g) = writeFn f + writeFn g := by
      ext1 t
      by_cases h : t ∈ U <;> simp [writeFn,extend,h]
    rw [e,((D_at f x).add (D_at g x)).deriv,mul_add]
  map_smul' b f := by
    have e : writeFn (b • f) = fun t => b * writeFn f t := by
      ext1 t
      by_cases h : t ∈ U <;> simp [writeFn,extend,h]
    rw [e,((D_at f x).const_mul b).deriv,RingHom.id_apply,smul_eq_mul,mul_left_comm]
  cont := by
    refine continuous_iff_continuousAt.mpr fun f => ?_
    exact tendsto_const_nhds.mul (((loc_uniform f).deriv
      (Eventually.of_forall fun g => (analytic g).differentiableOn) U.isOpen).tendsto_at x.property)

theorem atPoint_val (x : U) (f : Space U) :
    atPoint x f = x.val * deriv (writeFn f) x.val := rfl

theorem atPoint_power (x : starPlane) (n : ℕ) :
    atPoint x (power n) = (n:ℂ) * eval x (power n) := by
  have t : writeFn (power n) =ᶠ[𝓝 x.val] fun y => y^n := by
    filter_upwards [starPlane.isOpen.eventually_mem x.property] with y hy
    exact extend_eq _ hy
  rw [atPoint_val,t.deriv_eq,(hasDerivAt_pow n x.val).deriv,eval_eq,power_apply]
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.succ_sub_one,pow_succ]
    ring

theorem diff_power (p : stable u starPlane) (n : ℕ) :
    operator p (power n) = (u^n-1) • power n := by
  apply values_ext
  intro x
  change (u * x.val)^n - x.val^n = (u^n-1) * x.val^n
  rw [mul_pow,sub_one_mul]

theorem diff_atPoint (p : stable u starPlane) (x : starPlane) (n : ℕ) :
    atPoint x (operator p (power n)) = eval x (operator p ((n:ℂ) • power n)) := by
  rw [map_smul (operator p),diff_power,map_smul,map_smul,map_smul,atPoint_power,
    smul_eq_mul,smul_eq_mul,smul_eq_mul,mul_left_comm]

end ANNS.ChapterIII.Kazama.Euler
