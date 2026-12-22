module

public import ANNS.ChapterIII.OhsawaChartIntegral

/-! # ANNS III.2.194. Interior bounds with constants independent of the locally holomorphic test form. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2940000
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
    (g : Fundamental.Metric b) (v : Tests (HolBundle.Line.trivial A).data n 0)
variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]

abbrev closedOn (W : Opens X) (v : Tests (I₀).data n 0) :=
  (I₀).data.dbar W n 0 (onOpen W (testAsForm v)) = 0

def squareIntegral (g : Fundamental.Metric b) (W : Opens X) (v : Tests (I₀).data n 0) :=
  ∫ x in (W : Set X), normSq g (unitMetric A) v x ∂dV g

omit [T2Space X] in
theorem squareIntegral_nonneg (W : Opens X) : 0 ≤ squareIntegral g W v :=
  integral_nonneg (normSq_nonneg _ _ _)

omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X] in
theorem in_chartSet {x : X} (hx : x ∈ a.source) (hw : x ∈ W) : a x ∈ chartSet ha W :=
  (unitChart ha W).val.to_domain ⟨hx,hw⟩

theorem chart_interior (e : closedOn W v) {r : ℝ} {u : H n} (hr : 0 < r)
    (l : closedBall u (2*r) ⊆ chartSet ha W) (hx : x ∈ a.source) (hw : x ∈ W)
    (hy : a x ∈ ball u r) :
    factor g a (a x) * normSq g (unitMetric A) v x ≤
      ((MeasureTheory.volume : Measure (H n)).real (ball 0 r))⁻¹ * squareIntegral g W v := by
  have h := interior_estimate (chartSet ha W).isOpen (topCoeff_analytic ha v e) hr l hy
  have bnd := setIntegral_mono_set (chart_integrable ha g v W)
    (ae_of_all _ (fun _ => sq_nonneg _)) (Eventually.of_forall l)
  have he := topCoeff_density ha g v (W:=W) ⟨_,in_chartSet ha hx hw⟩
  dsimp only at he
  rw [a.left_inv hx] at he
  rw [he]
  let V := ((MeasureTheory.volume : Measure (H n)).real (ball 0 r))⁻¹
  have hv : 0 ≤ V := inv_nonneg.mpr (Plurisubharmonic.ball_pos _ _ hr).le
  refine (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left bnd hv))
    (by positivity : (0 : ℝ) ≤ 2 ^ n)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (chart_bound ha g v W) hv

include ha in
theorem chart_local (hx : x ∈ a.source) (hw : x ∈ W) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 x, ∀ v : Tests (I₀).data n 0,
      closedOn W v → normSq g (unitMetric A) v y ≤ C * squareIntegral g W v := by
  obtain ⟨R,hR,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((chartSet ha W).isOpen.mem_nhds (in_chartSet ha hx hw))
  let r := R / 2
  have hr : 0 < r := half_pos hR
  have e : closedBall (a x) (2*r) ⊆ chartSet ha W := by rwa [show 2*r = R by unfold r; ring]
  let t := factor g a (a x) / 2
  have t' := factor_pos g ha (a.map_source hx)
  have ht : 0 < t := half_pos t'
  let Z := ((MeasureTheory.volume : Measure (H n)).real (ball 0 r))⁻¹
  have hp : 0 < Z := inv_pos.mpr (Plurisubharmonic.ball_pos _ _ hr)
  have m := ((factor_smooth g ha).continuousOn.continuousAt
    (a.open_target.mem_nhds (a.map_source hx))).comp (a.continuousAt hx)
  refine ⟨t⁻¹ * Z,mul_pos (inv_pos.mpr ht) hp,?_⟩
  filter_upwards [a.open_source.eventually_mem hx,W.isOpen.eventually_mem hw,
    m.eventually (lt_mem_nhds (half_lt_self t')),
    (a.continuousAt hx).eventually (ball_mem_nhds (a x) hr)] with y hy hwy ty yr
  intro w ew
  rw [mul_assoc,le_inv_mul_iff₀ ht]
  exact (mul_le_mul_of_nonneg_right (le_of_lt ty) (normSq_nonneg _ _ _ _)).trans
    (chart_interior ha g w ew hr e hy hwy yr)

end ANNS.ChapterIII.Ohsawa

