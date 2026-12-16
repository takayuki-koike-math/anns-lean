module

public import Oka.Bounded
public import Mathlib.Analysis.Normed.Operator.Banach

/-! The Banach algebra of bounded holomorphic functions on an arbitrary finite-dimensional open set. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology ContDiff Classical
namespace Oka.Stein
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
open BoundedContinuousFunction
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

def extend {U : Opens V} (f : U →ᵇ ℂ) (z : V) : ℂ :=
  if h : z ∈ U then f ⟨z, h⟩ else 0

omit [NormedSpace ℂ V] in
@[simp] theorem extend_mem {U : Opens V} (f : U →ᵇ ℂ) (z : V) (hz : z ∈ U) :
    extend f z = f ⟨z, hz⟩ := dite_eq_left hz

def analyticAlgebra (U : Opens V) : Subalgebra ℂ (U →ᵇ ℂ) where
  carrier := {f | AnalyticOnNhd ℂ (extend f) U}
  algebraMap_mem' c := by
    apply (show AnalyticOnNhd ℂ (fun _ : V => c) (U : Set _) from analyticOnNhd_const).congr U.isOpen
    intro z hz
    change z ∈ U at hz
    simp [extend, hz]
  add_mem' hf hg := (hf.add hg).congr U.isOpen (fun z hz => by
    change z ∈ U at hz
    simp [extend, hz])
  mul_mem' hf hg := (hf.mul hg).congr U.isOpen (fun z hz => by
    change z ∈ U at hz
    simp [extend, hz])
  zero_mem' := by
    apply (show AnalyticOnNhd ℂ (fun _ : V => (0 : ℂ)) (U : Set _) from analyticOnNhd_const).congr U.isOpen
    intro z hz
    change z ∈ U at hz
    simp [extend, hz]
  one_mem' := by
    apply (show AnalyticOnNhd ℂ (fun _ : V => (1 : ℂ)) (U : Set _) from analyticOnNhd_const).congr U.isOpen
    intro z hz
    change z ∈ U at hz
    simp [extend, hz]

abbrev BoundedHolomorphic (U : Opens V) := ↥(analyticAlgebra U)

namespace BoundedHolomorphic
variable {U : Opens V}

def function (f : BoundedHolomorphic U) : V → ℂ := extend f.val

theorem analytic (f : BoundedHolomorphic U) : AnalyticOnNhd ℂ f.function U := f.property

@[simp] theorem function_apply (f : BoundedHolomorphic U) (z : U) :
    f.function z = f.val z := extend_mem _ _ z.property

theorem norm_apply_le (f : BoundedHolomorphic U) (z : U) : ‖f.function z‖ ≤ ‖f‖ :=
  (function_apply f z) ▸ f.val.norm_coe_le_norm z

def ofFun (f : V → ℂ) (hf : AnalyticOnNhd ℂ f U)
    (M : ℝ) (hb : ∀ z ∈ U, ‖f z‖ ≤ M) : BoundedHolomorphic U :=
  ⟨BoundedContinuousFunction.ofNormedAddCommGroup (fun z : U => f z)
    hf.continuousOn.domRestrict M (fun z => hb z z.property),
    hf.congr U.isOpen (fun z hz => by
      change z ∈ U at hz
      simp [extend, hz])⟩

theorem ofFun_apply (f : V → ℂ) (hf : AnalyticOnNhd ℂ f U)
    (M : ℝ) (hb : ∀ z ∈ U, ‖f z‖ ≤ M) {z : V} (hz : z ∈ U) :
    (ofFun f hf M hb).function z = f z := by simp [ofFun, function, extend, hz]

theorem ofFun_norm_le (f : V → ℂ) (hf : AnalyticOnNhd ℂ f U)
    (M : ℝ) (hM : 0 ≤ M) (hb : ∀ z ∈ U, ‖f z‖ ≤ M) :
    ‖ofFun f hf M hb‖ ≤ M :=
  (BoundedContinuousFunction.norm_le hM).mpr (fun z => hb z z.property)

end BoundedHolomorphic

theorem analyticAlgebra_isClosed [FiniteDimensional ℂ V]
    (U : Opens V) : IsClosed (analyticAlgebra U : Set (U →ᵇ ℂ)) := by
  have : ProperSpace V := FiniteDimensional.proper ℂ _
  apply IsSeqClosed.isClosed
  intro f g hf hlim
  have hu := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hlim
  have hv : TendstoUniformlyOn (fun n => extend (f n)) (extend g) atTop U := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.mp hu ε hε] with n hn
    intro z hz
    simpa only [extend_mem _ _ hz] using hn ⟨z, hz⟩
  exact Cauchy.analyticOnNhd_of_differentiableOn U.isOpen
    (Preparation.holomorphic_locally_uniform_limit_fderiv U.isOpen
      (fun n => AnalyticOnNhd.differentiableOn (hf n)) hv.tendstoLocallyUniformlyOn).1

instance boundedHolomorphicComplete [FiniteDimensional ℂ V]
    (U : Opens V) : CompleteSpace (BoundedHolomorphic U) :=
  (analyticAlgebra_isClosed U).completeSpace_coe


theorem BoundedHolomorphic.cont_eval {U : Opens V} (x : U) :
    Continuous (fun f : BoundedHolomorphic U => f.val x) :=
  (continuous_apply x).comp (BoundedContinuousFunction.continuous_coe.comp continuous_subtypeVal)

end Oka.Stein
