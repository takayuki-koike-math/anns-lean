module

public import ANNS.ChapterIII.OhsawaScalarFlat

/-! # ANNS III.2.192. Conjugation of scalar test forms and the flat inner product. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Ohsawa.Hartogs

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5500
open ComplexTangent ComplexGeometry Filter Set Function
open scoped Topology ContDiff Manifold ComplexOrder ComplexConjugate
open HolBundle HolBundle.Presentation Bidegree Bidegree.WithFrame
open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped TensorProduct Bundle InnerProductSpace LinearPMap
open Hodge MeasureTheory HodgeVolume GraphCore L2Existence
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {x y : X} {n p q r : ℕ}
variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (_root_.Bundle.TotalSpace (H 1) V)] {P : Presentation A V 1}
variable {b : A.Pure n} (g : Fundamental.Metric b) {h k : P.Metric}
variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]
variable {M c : ℝ}
variable {χ : X → ℝ}
local notation "L₀" => ProductBundle.bundle A 1
open Atlas Atlas.Pure

open Dolbeault
local notation "ℒ" => ScalarForms.line A
local notation "𝕙" => Ohsawa.flatLine b
open scoped Matrix
variable {K : Set X} {i j l : ℕ}
open ScalarForms (line)
open ScalarForms.Smooth (Sections coeff coeff_bar coeff_ext bar standard_metric)

abbrev mix (v : Sections A ⊤ p q) := (ℒ).asMixed ⊤ p q v

omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X] in
theorem scalar_point (a : (ℒ).Display) (hx : x ∈ a.base) (v w : Sections A ⊤ p q) :
    point g 𝕙 (mix v) (mix w) x =
      metricGram ((a.baseMetric g).m (a.e x))
        (Bidegree.evaluate a.domain (a.e x) (ScalarForms.Smooth.coeff a le_top v))
        (Bidegree.evaluate a.domain (a.e x) (ScalarForms.Smooth.coeff a le_top w)) := by
  let t : (ℒ).Inside ⊤ := ⟨ScalarForms.standard a,le_top⟩
  rw [scalar_flat,point_chart g _ _ _ t hx,pointPair]
  simp only [t,standard_metric,map_one,fiber,Fin.sum_univ_one,Matrix.one_apply_eq,one_mul]
  rfl

omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X] in
theorem point_bar (v w : Sections A ⊤ p q) (x : X) :
    point g 𝕙 (mix (bar v)) (mix (bar w)) x = point g 𝕙 (mix w) (mix v) x := by
  obtain ⟨a,hx⟩ := (ℒ).displays_cover x
  rw [scalar_point g a hx,scalar_point g a hx,coeff_bar,coeff_bar,evaluate_bar,evaluate_bar]
  exact metricGram_bar ((a.baseMetric g).pos _ (a.to_domain hx)) _ _

omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X] in
include g in
theorem bar_compact (v : Tests ℒ p q) : Compact (mix (bar (testAsForm v))) := by
  obtain ⟨K,c,s⟩ := test_compact v
  refine ⟨K,c,fun a z hz => ?_⟩
  by_contra h
  have hp := point_pos g 𝕙 _ a z h
  rw [← point_at g 𝕙,point_bar,point_at g 𝕙 _ _ a z] at hp
  change 0 < pointPair g 𝕙 v.val v.val a z at hp
  rw [pointPair,s a z hz,fiber_zero] at hp
  exact (lt_irrefl _ hp)

def barTest (g : Fundamental.Metric b) (v : Tests ℒ p q) : Tests ℒ q p :=
  ⟨mix (bar (testAsForm v)),(bar (testAsForm v)).property.2,bar_compact g v⟩

theorem bar_test_inner (v w : Tests ℒ p q) :
    ⟪embed g 𝕙 q p (barTest g v),embed g 𝕙 q p (barTest g w)⟫_ℂ =
      ⟪embed g 𝕙 p q w,embed g 𝕙 p q v⟫_ℂ := by
  rw [embed_inner,embed_inner]
  exact integral_congr_ae (ae_of_all _ (point_bar g (testAsForm w) (testAsForm v)))

end ANNS.ChapterIII.Ohsawa.Hartogs

