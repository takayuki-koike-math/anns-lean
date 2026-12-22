module

public import ANNS.ChapterIII.OhsawaIncreasingDensity

/-! # ANNS III.2.192. An (0,q) test contracts when passing to a smaller Hermitian metric. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2780000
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

open Serre
variable {Ω : Opens X}
local notation "𝒪ₚ" b:arg Ω:arg => Atlas.open_pure b Ω
local notation "∂₀" Ω:arg => frontier (Ω : Set X)

variable (m : Fundamental.Metric b)

omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X] in
theorem bottom_point (h : P.Metric) (d : HodgeVolume.Dominates m g) (v : Tests P 0 q) (x : X) :
    ratio m g x * ‖atFibre g h 0 q x v‖ ^ 2 ≤ ‖atFibre m h 0 q x v‖ ^ 2 := by
  rw [atFibre_norm_sq,atFibre_norm_sq]
  apply ratio_real_le
  rw [center_point,center_point]
  exact bottom_array (g.property.1 _) (m.property.1 _) (d x)
    (h.eval_posDef _ _) (degree_center (test_degree v) b x)

theorem bottom_norm (h : P.Metric) (d : HodgeVolume.Dominates m g) (v : Tests P 0 q) :
    ‖embed g h 0 q v‖ ≤ ‖embed m h 0 q v‖ := by
  obtain ⟨hi,he⟩ := embed_square g h v
  obtain ⟨hk,hf⟩ := embed_square m h v
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← he,← hf,integral_change m g]
  exact integral_mono ((integrable_change m g).mp hi) hk (bottom_point g m h d v)

theorem bottom_dist (h : P.Metric) (d : HodgeVolume.Dominates m g) (v w : Tests P 0 q) :
    dist (embed g h 0 q v) (embed g h 0 q w) ≤ dist (embed m h 0 q v) (embed m h 0 q w) := by
  rw [dist_eq_norm,dist_eq_norm,← map_sub,← map_sub]
  exact bottom_norm g m h d _

end ANNS.ChapterIII.Ohsawa.Hartogs

