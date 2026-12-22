module

public import ANNS.ChapterIII.OhsawaPointDensity

/-! # ANNS III.2.194. Intrinsic uniform bounds imply uniform bounds of coefficients in every chart. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3140000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Ohsawa

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5500
open ComplexTangent ComplexGeometry Filter Set Function
open scoped Topology ContDiff Manifold ComplexOrder ComplexConjugate
open HolBundle HolBundle.Presentation Bidegree Bidegree.WithFrame
open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped TensorProduct Bundle InnerProductSpace LinearPMap
open Hodge MeasureTheory HodgeVolume GraphCore L2Existence
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {x y : X} {n p q r : ℕ}
open KodairaEmbedding Plurisubharmonic Plurisubharmonic.Strict
variable {b : A.Pure n} {ψ : X → ℝ} {c : ℝ} {K : Set X} {W U : Opens X}
open Metric Positivity
open scoped ENNReal
open DisplayProbe
local notation "I₀" => HolBundle.Line.trivial A
variable {a : OpenPartialHomeomorph X (H n)} (ha : A.Admits ⟨n,a⟩)
    (g : Fundamental.Metric b) (v : ScalarHol A U n)
variable [T2Space X] [CompactSpace X]

def chartPoint (U : Opens X) : C(↥(chartSet ha U),X) where
  toFun z := a.symm z
  continuous_toFun := continuousOn_iff_continuous_domRestrict.mp
    (a.continuousOn_symm.mono (show (chartSet ha U : Set (H n)) ⊆ a.target from
      fun _ h => h.1))

omit [T2Space X] [CompactSpace X] in
theorem chartPoint_mem (z : chartSet ha U) : chartPoint ha U z ∈ U := z.property.2.2

omit [T2Space X] [CompactSpace X] in
theorem factor_bound {T : Set (chartSet ha U)} (k : IsCompact T) :
    ∃ M : ℝ, 0 < M ∧ ∀ z ∈ T, factor g a z.val ≤ M := by
  have d : Continuous (fun z : chartSet ha U => factor g a z.val) :=
    continuousOn_iff_continuous_domRestrict.mp
      ((factor_smooth g ha).continuousOn.mono (show (chartSet ha U : Set (H n)) ⊆ a.target from
        fun _ h => h.1))
  obtain ⟨M,q⟩ := k.exists_bound_of_continuousOn d.continuousOn
  exact ⟨max M 1,lt_max_of_lt_right one_pos,fun z hz =>
    le_max_of_le_left ((le_abs_self _).trans (q z hz))⟩

include g in
theorem chart_close {T : Set (chartSet ha U)} (k : IsCompact T) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v w : ScalarHol A U n,
      (∀ x ∈ chartPoint ha U '' T, density g (v - w) x < δ) →
      ∀ z ∈ T, dist (localContinuous ha v z) (localContinuous ha w z) < ε := by
  obtain ⟨M,m,q⟩ := factor_bound ha g k
  refine ⟨(2 ^ n * ε ^ 2)/M,by positivity,?_⟩
  intro v w e z hz
  have t := factor_pos g ha z.property.1
  have l : density g (v-w) (chartPoint ha U z) < (2^n*ε^2)/M := e _ (mem_image_of_mem _ hz)
  have u : factor g a z.val * density g (v-w) (a.symm z) < 2 ^ n * ε ^ 2 := by
    apply (mul_lt_mul_of_pos_left l t).trans_le
    exact (mul_le_mul_of_nonneg_right (q z hz) (by positivity : 0 ≤ (2 ^ n * ε ^ 2) / M)).trans
      (le_of_eq (mul_div_cancel₀ _ m.ne'))
  rw [point_density ha g (v-w) z] at u
  have q' := (mul_lt_mul_iff_right₀ (by positivity : 0 < (2 : ℝ)^n)).mp u
  have q'' : ‖localTop ha (v-w) z‖ < ε := lt_of_pow_lt_pow_left₀ 2 he.le q'
  change ‖localMap ha (v-w) z‖ < ε at q''
  rw [map_sub (localMap (U:=U) ha) v w,ContinuousMap.sub_apply] at q''
  rw [dist_eq_norm]
  exact q''

end ANNS.ChapterIII.Ohsawa

