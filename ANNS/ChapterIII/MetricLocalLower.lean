module

public import ANNS.ChapterIII.MetricKernelOrder

/-! # ANNS III.2.113. Local regularization asymptotically preserves every continuous curvature lower bound. -/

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
open Bidegree Positivity Jet MeasureCoefficients
open scoped TensorProduct
variable {Ω : Opens (H n)} {f q : H n → ℝ} {z : H n} {r : ℝ}

namespace WeightChart

variable (i : WeightChart L) (s : L.SingularMetric)

theorem truncated_eq (j : ℕ) (hx : x ∈ i.region) :
    EqOn (i.truncated s) (s.weight i.a ∘ i.a.e.symm)
      (closedBall (i.a.e x) (radius i.spanRadius j)) := by
  intro y hy
  have hd : i.r + radius i.spanRadius j ≤ i.R := by
    have ht := radius_le i.span_pos.le j
    unfold spanRadius at ht ⊢
    linarith [i.lt]
  exact indicator_of_mem (room_ball _ hd _ hx.2 hy) _

theorem raw_matrix_nn (hp : s.Semipositive) (j : ℕ) (hx : x ∈ i.region) :
    (Strict.matrix (s.mollified i.a i.z i.r i.R j) (i.a.e x)).PosSemidef := by
  have ht := s.regularization i.a hp i.lt i.room
  exact (proposition_2_81 isOpen_ball ((ht.smooth j).of_le (by simp)).contDiffOn).mp
    (ht.psh j) _ hx.2

variable {b : A.Pure n} (g : Fundamental.Metric b) {ε : X → ℝ}

/-- The comparison matrix is frozen at the center. No derivative of ε is
used. The mollification scale can be chosen small enough also in dimension 0. -/
theorem raw_matrix_tail (hc : Continuous ε) (hs : SingularLower g s ε)
    (hx : x ∈ i.region) (hd : d < ε x) :
    ∀ᶠ j in atTop,
      (Strict.matrix (s.mollified i.a i.z i.r i.R j) (i.a.e x) -
        (d : ℂ) • (i.a.baseMetric g).m (i.a.e x)).PosSemidef := by
  have hv := i.a.to_domain hx.1
  have h' : d < ε (i.a.e.symm (i.a.e x)) := by rwa [i.a.e.left_inv (i.a.source hx.1)]
  have he := freeze g hc i.a hv h'
  obtain ⟨N,hN⟩ := small_radii (inter_mem (i.a.domain.isOpen.mem_nhds hv) he) i.span_pos
  filter_upwards [eventually_ge_atTop N] with j hj
  have hsub := hN.self_of_nhds j hj
  exact kernel_order (B := lowerMatrix g ε i.a) (hs i.a) (lowerTrace_continuous g hc i.a)
    (fun y hy => real_smul_hermitian ((i.a.baseMetric g).pos y hy).isHermitian _)
    (i.integrable s).locallyIntegrable (radius_pos i.span_pos j)
    (fun _ hz => (hsub hz).1) (i.truncated_eq s j hx)
    (real_smul_hermitian ((i.a.baseMetric g).pos _ hv).isHermitian _)
    (fun _ hz => (hsub hz).2)

end WeightChart

end ANNS.ChapterIII.MetricRegularization

