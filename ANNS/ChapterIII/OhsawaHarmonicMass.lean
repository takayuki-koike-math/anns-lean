module

public import ANNS.ChapterIII.OhsawaGeometry
public import ANNS.ChapterIII.CurvatureFatou
public import ANNS.ChapterIII.CurvatureInverseBound

/-! # ANNS III.2.192. Vanishing on the positive locus for the maximal harmonic kernel. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2550000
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

variable {d : X → ℝ}

omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X] in
theorem zero_bound (w : Bounds g h p q d) (j : ∀ x, 0 ≤ d x) :
    Bounds g h p q (fun _ => 0) := by
  intro a z v e
  exact (mul_le_mul_of_nonneg_right (j _)
    (Complex.nonneg_iff.mp (fiber_nonneg ((a.val.baseMetric g).pos _ z.property)
      (h.eval_posDef a.val z) v)).1).trans (w a z v e)

theorem harmonic_patch (cpl : g.Complete) (kg : g.Kahler)
    (w : Bounds g h p (q+1) d) (j : ∀ x, 0 ≤ d x) {u : L2Forms g h p (q+1)}
    (a : (u,0) ∈ (Hodge.dolbeault g h p (q+1)).graph)
    (z : (u,0) ∈ (Hodge.dolbeault g h p q).adjoint.graph) :
    ∀ᵐ x ∂dV g, 0 < d x → sectionOf g h u x = 0 := by
  obtain ⟨hi,he⟩ := formula_178_joint g h cpl kg (zero_bound g w j) a z
  simp only [norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero] at he
  have hp : ∀ x, d x * ‖sectionOf g h u x‖ ^ 2 ≤ nakanoDensity g h u x :=
    fun x => bounds_fibre g h w x _
  have hn : ∀ x, 0 ≤ nakanoDensity g h u x :=
    fun x => (mul_nonneg (j x) (sq_nonneg _)).trans (hp x)
  have hz := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hn) hi).mp
    (le_antisymm he (integral_nonneg hn))
  filter_upwards [hz] with x hx
  intro hpos
  by_contra hv
  exact (not_lt.mpr (show nakanoDensity g h u x ≤ 0 from hx.le))
    ((mul_pos hpos (sq_pos_of_pos (norm_pos_iff.mpr hv))).trans_le (hp x))

end ANNS.ChapterIII.Ohsawa.Hartogs
