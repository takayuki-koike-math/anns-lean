module

public import ANNS.ChapterIII.MetricRelativeOrder
public import ANNS.ChapterIII.SmoothCurrentComparison
public import ANNS.ChapterIII.GlobalRegularizationInput

/-! # ANNS III.2.113. The exact continuous pointwise curvature error in arbitrary dimension. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2350000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.MetricRegularization

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400

open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open ComplexTangent Filter Set Function Atlas HolBundle HolBundle.Presentation Bundle
open Plurisubharmonic Plurisubharmonic.Representation Plurisubharmonic.Mollifier
open MeasureTheory _root_.Metric
open scoped Topology Manifold ContDiff Classical ComplexOrder ComplexConjugate

variable {X : Type} [TopologicalSpace X] {A : Atlas X}
    {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H 1) V)] {L : Presentation A V 1}
    {x y : X} {n : ℕ}
open HolBundle.Presentation.Hodge
open OneOne Bidegree.FiberHodge KodairaEmbedding Hypersurface Levi
open scoped Matrix
variable {m : ℕ} {G R S : OneOne.Mat n} {c d : ℝ}
variable {b : A.Pure n} (g : Fundamental.Metric b) (h : L.Metric) {ε : X → ℝ}

def Meets (x : X) (t : ℝ) := (centralCurvature h b x - (t : ℂ) • g.val x).PosSemidef

theorem meets_iff (x : X) (t : ℝ) : Meets g h x t ↔ ∀ i, t ≤ eigenvalue g h x i := by
  let a := (Metric.center L b x).val
  let z := atCenter L b x
  have he : ∀ i, eigenvalue g h x i = displayEigen g h a z i := eigenvalue_center g h x
  simp only [he]
  unfold Meets centralCurvature
  rw [← center_base g L x]
  exact order_eigen_iff ((a.baseMetric g).pos z z.property) (curvature_hermitian h a z) t

/-- Positive part of the gap at the bottom of the ordered spectrum.
A zero-dimensional tangent space has zero deficit. -/
def deficit (ε : X → ℝ) (x : X) : ℝ :=
  if hn : 0 < n then max 0 (ε x - eigenvalue g h x ⟨0,hn⟩) else 0

theorem deficit_cont (hc : Continuous ε) : Continuous (deficit g h ε) := by
  unfold deficit
  by_cases hn : 0 < n
  · simp only [dite_eq_left hn]
    exact continuous_const.max (hc.sub (continuous_eigenvalue g h _))
  simp only [dite_eq_right hn]
  exact continuous_const

theorem deficit_nn (ε : X → ℝ) (x : X) : 0 ≤ deficit g h ε x := by
  unfold deficit
  split
  · exact le_max_left _ _
  exact le_rfl

theorem deficit_le (ε : X → ℝ) (x : X) {t : ℝ} (ht : 0 ≤ t) :
    deficit g h ε x ≤ t ↔ Meets g h x (ε x - t) := by
  rw [meets_iff]
  by_cases hn : 0 < n
  · rw [deficit,dite_eq_left hn,max_le_iff,and_iff_right ht]
    constructor
    · intro he i
      have hj := monotone_eigenvalue g h x
        (show (⟨0,hn⟩ : Fin n) ≤ i from Nat.zero_le _)
      linarith
    intro he
    linarith [he ⟨0,hn⟩]
  rw [deficit,dite_eq_right hn]
  exact ⟨fun _ i => (hn (Nat.zero_lt_of_lt i.isLt)).elim, fun _ => ht⟩

theorem deficit_lower (ε : X → ℝ) : SmoothCurvatureLower g h (ε - deficit g h ε) :=
  fun x => (deficit_le g h ε x (deficit_nn g h ε x)).mp le_rfl

theorem deficit_zero {a : ℕ → L.Metric} (x : X)
    (he : ∀ t : ℝ, 0 < t → ∀ᶠ j in atTop, Meets g (a j) x (ε x - t)) :
    Tendsto (fun j => deficit g (a j) ε x) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun _ h => Eventually.of_forall fun j =>
    h.trans_le (deficit_nn g (a j) ε x),?_⟩
  intro t ht
  filter_upwards [he _ (half_pos ht)] with j hj
  exact ((deficit_le g (a j) ε x (half_pos ht).le).mpr hj).trans_lt (half_lt_self ht)

end ANNS.ChapterIII.MetricRegularization

