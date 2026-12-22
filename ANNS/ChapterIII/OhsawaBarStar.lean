module

public import ANNS.ChapterIII.OhsawaScalarBar
public import ANNS.ChapterIII.UnitaryConjugate

/-! # ANNS III.2.192. Identities for the scalar conjugate star on compact tests. -/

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

omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X] in
theorem bar_star (e : n-p = i) (f : n-q = j) (v : Tests ℒ p q) :
    starTest g ℒ q p e f (barTest g v) = barTest g (starTest g ℒ p q f e v) := by
  subst i j
  have hx : testAsForm (starTest g ℒ q p rfl rfl (barTest g v)) =
      bar (testAsForm (starTest g ℒ p q rfl rfl v)) := by
    apply ScalarForms.Smooth.coeff_ext
    intro a ha
    rw [coeff_bar]
    change FiberHodge.operator (a.baseMetric g) smooth_hodge
      (ScalarForms.Smooth.coeff a ha (bar (testAsForm v))) =
      barField (barScalar a.domain) (FiberHodge.operator (a.baseMetric g) smooth_hodge
        (ScalarForms.Smooth.coeff a ha (testAsForm v)))
    rw [coeff_bar]
    exact Partners.star_cbar _ _
  exact Subtype.ext (congrArg mix hx)

omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X] in
theorem hol_bar_test (v : Tests ℒ p q) :
    Hodge.hol 𝕙 ⊤ (barTest g v).val = mix (bar (ScalarForms.Smooth.anti (testAsForm v))) := by
  change Hodge.hol 𝕙 ⊤ (mix (bar (testAsForm v))) = _
  unfold mix
  rw [scalar_flat,ScalarForms.Smooth.flat_hol,ScalarForms.Smooth.hol_bar]

omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X] in
theorem anti_bar_test (v : Tests ℒ p q) :
    Hodge.anti ℒ ⊤ (barTest g v).val = mix (bar (ScalarForms.Smooth.hol (testAsForm v))) := by
  rw [← ScalarForms.Smooth.anti_bar]
  rfl

omit [T2Space X] in
theorem l2Norm_bar (v : Sections A ⊤ p q) :
    l2Norm g 𝕙 (mix (bar v)) = l2Norm g 𝕙 (mix v) := by
  simp only [l2Norm,l2,point_bar]

theorem bar_norm (v : Tests ℒ p q) :
    ‖embed g 𝕙 q p (barTest g v)‖ = ‖embed g 𝕙 p q v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [embed_norm_sq,embed_norm_sq]
  exact congrArg (fun z : ℝ => z^2) (l2Norm_bar g (testAsForm v))

omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X] in
theorem star_inner_point (e : n-q = i) (f : n-p = j) (v w : Tests ℒ p q) (x : X) :
    point g 𝕙 (starTest g ℒ p q e f v).val (starTest g ℒ p q e f w).val x =
    point g 𝕙 v.val w.val x := point_star g 𝕙 _ _ x

end ANNS.ChapterIII.Ohsawa.Hartogs

