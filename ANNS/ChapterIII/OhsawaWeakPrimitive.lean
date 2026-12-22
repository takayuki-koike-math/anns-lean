module

public import ANNS.ChapterIII.OhsawaOppositeTest
public import ANNS.ChapterIII.DolbeaultTestSupport

/-! # ANNS III.2.192. Controlled L² primitives for smooth compactly supported closed (0,1) data. -/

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

theorem weak_primitive [PreconnectedSpace X] (cpl : g.Complete) (kg : g.Kahler)
    (r : BoundedTrace g) (s : n = q+2) (e : q+1 ≤ n) (w : PatchWeight g e χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : Tests ℒ 0 1, testD ℒ 0 1 v = 0 →
      ∃ u : L2Forms g 𝕙 0 0,
        (u,embed g 𝕙 0 1 v) ∈ (Hodge.dolbeault g 𝕙 0 0).graph ∧
          ‖u‖ ≤ C * ‖embed g 𝕙 0 1 v‖ := by
  obtain ⟨C,hC,a⟩ := flat_inequality g cpl kg r s e w
  have t : n-1 = q+1 := by omega
  refine ⟨C,hC,fun v hv => ?_⟩
  have bound (z : Tests ℒ 0 1) :
      ‖⟪embed g 𝕙 0 1 z,embed g 𝕙 0 1 v⟫_ℂ‖ ^ 2 ≤
      (C * ‖embed g 𝕙 0 1 v‖)^2 * ‖embed g 𝕙 0 0 (testB g 𝕙 0 0 z)‖ ^ 2 := by
    have r₁ := a (oppositeTest g t v) (oppositeTest g t z) (opposite_coclosed g t v hv)
    rw [opposite_inner,opposite_norm,opposite_derivative,mul_comm _ C] at r₁
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) r₁ _
  obtain ⟨u,d,f⟩ := maximal_test_range (dolbeaultPair g 𝕙 0 0)
    (g := embed g 𝕙 0 1 v) (embed_dense g 𝕙 0 0) (embed_dense g 𝕙 0 1)
    (sq_nonneg (C * ‖embed g 𝕙 0 1 v‖)) bound
  exact ⟨u,d,le_of_sq_le_sq f (by positivity)⟩

def asTest (v : (ℒ).Form ⊤ p q) (k : v ∈ compactA ℒ b p q) : Tests ℒ p q :=
  ⟨mix v,v.property.2,(tests_iff b v).mp k⟩

omit [MeasurableSpace X] [BorelSpace X] in
theorem asTest_closed (v : (ℒ).Form ⊤ p q) (k : v ∈ compactA ℒ b p q)
    (d : (ℒ).dbar ⊤ p q v = 0) : testD ℒ p q (asTest v k) = 0 :=
  Subtype.ext ((congrArg ((ℒ).asMixed ⊤ p (q+1)) d).trans (map_zero _))

theorem primitive_distribution [PreconnectedSpace X] (cpl : g.Complete) (kg : g.Kahler)
    (r : BoundedTrace g) (s : n = q+2) (e : q+1 ≤ n) (w : PatchWeight g e χ)
    (v : (ℒ).Form ⊤ 0 1) (k : v ∈ compactA ℒ b 0 1) (d : (ℒ).dbar ⊤ 0 1 v = 0) :
    ∃ u : L2Forms g 𝕙 0 0,
      (u,embed g 𝕙 0 1 (asTest v k)) ∈ (Hodge.dolbeault g 𝕙 0 0).graph ∧
      (ℒ).currentDbar ⊤ 0 0 (asDistribution g 𝕙 0 0 u) = (ℒ).embedForm ⊤ 0 1 v := by
  obtain ⟨C,_,a⟩ := weak_primitive g cpl kg r s e w
  obtain ⟨u,hu,_⟩ := a (asTest v k) (asTest_closed v k d)
  refine ⟨u,hu,?_⟩
  rw [distribution_graph g 𝕙 cpl hu,asDistribution_test]
  rfl

end ANNS.ChapterIII.Ohsawa.Hartogs
