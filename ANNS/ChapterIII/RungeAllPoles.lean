module

public import ANNS.ChapterIII.RungeMeromorphicCoordinates
public import ANNS.ChapterIII.CurvePositivity

/-! # ANNS III.2.179. Global approximation on the punctured compact curve -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.CurveRunge


open ComplexGeometry ComplexTangent TopologicalSpace Atlas
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Atlas X} {B : Atlas Y} {F : X → Y} {a : Chart Y}
    {U : Opens X} {K : Set X} {f : X → ℂ} {ε : ℝ}

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed
open AnalyticGeometry Cartier Cartier.Twist LocalEquation Fractions
variable {R : LocRingSpC} {J D : Cartier.Divisor R} {W : Opens R.space}

open KodairaEmbedding Ohsawa DivisorMetric
open QuotientCoherence (germAt)
open scoped nonZeroDivisors
variable (P : Cartier.Divisor A.object) (hP : Effective P)

open CurveIndex
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext CurveIndex.carrierCompact

variable [T2Space X] [SecondCountableTopology X] [CompactSpace X] [ConnectedSpace X]
    (b : A.Pure 1) {D : Weil.Divisor A.object} (hD : Weil.Effective D)
local notation "Ω" => outside A D

include hD in
theorem degree_pos (h : D ≠ 0) :
    0 < algebraicDegree b (HolBundle.Line.cl (divisorLine A D)) := by
  rw [divisorLine,bundle_class]
  exact lt_of_not_ge (fun hle => h (effective_zero b D hD hle))

include b hD in
theorem positive_metric (h : D ≠ 0) : ∃ g : (divisorLine A D).data.Metric,g.IsPositive :=
  positive_of_degree b _ (degree_pos b hD h)

include b hD in
theorem large_interpolates (h : D ≠ 0) :
    Interpolates (bundle A ((ofWeil A.manifold D)^(2 * genus A + 1))) := by
  have hh := degree_pos b hD h
  rw [divisorLine,bundle_class] at hh
  apply interpolation_high b
  rw [bundle_class,power_pic,map_nsmul,nsmul_eq_mul]
  push_cast
  exact lt_of_lt_of_le (lt_add_one _) (le_mul_of_one_le_right (by positivity) (by omega))

include b in
theorem approximate_outside (h : D ≠ 0) (hf : ∀ x ∈ Ω,A.Good f x)
    {K : Set Ω} (hk : IsCompact K) (he : 0 < ε) :
    ∃ g ∈ algebra (effectiveCartier hD) Ω,∀ x ∈ K,‖f x.val - g x‖ < ε :=
  approximate_multiple _ (effectiveCartier hD) (Nat.succ_pos _) (large_interpolates b hD h)
    (by rw [toWeil_ofWeil]) hf hk he

end ANNS.ChapterIII.CurveRunge
