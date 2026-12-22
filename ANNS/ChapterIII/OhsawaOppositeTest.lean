module

public import ANNS.ChapterIII.OhsawaBarStar

/-! # ANNS III.2.192. Adjoints of (0,1) tests as derivatives of (n,n−1) tests. -/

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

def oppositeTest (g : Fundamental.Metric b) (e : n-1 = q+1) (v : Tests ℒ 0 1) :
    Tests ℒ n (q+1) := starTest g ℒ 1 0 (Nat.sub_zero n) e (barTest g v)

theorem opposite_inner (e : n-1 = q+1) (v w : Tests ℒ 0 1) :
    ⟪embed g 𝕙 n (q+1) (oppositeTest g e v),embed g 𝕙 n (q+1) (oppositeTest g e w)⟫_ℂ =
      ⟪embed g 𝕙 0 1 w,embed g 𝕙 0 1 v⟫_ℂ := by
  rw [← bar_test_inner g v w,embed_inner,embed_inner]
  exact integral_congr_ae (ae_of_all _
    (star_inner_point g (Nat.sub_zero n) e (barTest g w) (barTest g v)))

theorem opposite_norm (e : n-1 = q+1) (v : Tests ℒ 0 1) :
    ‖embed g 𝕙 n (q+1) (oppositeTest g e v)‖ = ‖embed g 𝕙 0 1 v‖ :=
  (star_embed g 𝕙 (Nat.sub_zero n) e (barTest g v)).trans (bar_norm g v)

theorem opposite_derivative (e : n-1 = q+1) (v : Tests ℒ 0 1) :
    ‖embed g 𝕙 n (q+2) (testD ℒ n (q+1) (oppositeTest g e v))‖ =
      ‖embed g 𝕙 0 0 (testB g 𝕙 0 0 v)‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [embed_norm_sq,embed_norm_sq,testD_val,testB_val,oppositeTest,bar_star,anti_bar_test,
    l2Norm_bar]
  let a := starTest g ℒ 0 1 e (Nat.sub_zero n) v
  change l2Norm g 𝕙 (mix (ScalarForms.Smooth.hol (testAsForm a))) ^ 2 =
    l2Norm g 𝕙 (starE g ℒ ⊤ (Hodge.hol 𝕙 ⊤ (mix (testAsForm a)))) ^ 2
  rw [star_l2,scalar_flat]
  unfold mix
  rw [ScalarForms.Smooth.flat_hol]

omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] in
theorem opposite_coclosed (e : n-1 = q+1) (v : Tests ℒ 0 1) (hv : testD ℒ 0 1 v = 0) :
    testB g 𝕙 n q (oppositeTest g e v) = 0 := by
  apply Subtype.ext
  rw [testB_val]
  change starE g ℒ ⊤ (Hodge.hol 𝕙 ⊤
    (starE g ℒ ⊤ (starE g ℒ ⊤ (barTest g v).val))) = 0
  have hz : ScalarForms.Smooth.anti (testAsForm v) = 0 := by
    rw [ScalarForms.Smooth.anti,testAsForm_d,hv]
    rfl
  rw [star_square g (test_degree (barTest g v)),map_smul,hol_bar_test,hz,map_zero,
    mix,map_zero,smul_zero,map_zero]

end ANNS.ChapterIII.Ohsawa.Hartogs
