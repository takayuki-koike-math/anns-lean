module

public import ANNS.ChapterIII.MetricSpectralDeficit
public import ANNS.ChapterIII.LowerCurrentCriterion
public import ANNS.ChapterIII.MetricActiveWindows

/-! # ANNS III.2.113. Testing a nonconstant lower current bound against a translated kernel. -/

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

theorem real_smul_hermitian (hg : G.IsHermitian) (c : ℝ) :
    ((c : ℂ) • G).IsHermitian :=
  hg.smul (show IsSelfAdjoint (c : ℂ) from Complex.conj_ofReal c)

/-- A lower bound is needed only on the ball carrying the test function. -/
theorem trace_kernel {B : H n → H n → ℝ} (hb : TraceLower Ω f B)
    (hc : ∀ v, ContinuousOn (B v) Ω) (hq : LocallyIntegrable q MeasureTheory.volume)
    (hr : 0 < r) (hs : closedBall z r ⊆ Ω) (he : EqOn q f (closedBall z r))
    (v : H n) (h : ∀ y ∈ closedBall z r, c ≤ B v y) :
    c ≤ traceDir v (smooth r q) z := by
  let ψ := kernelTest z hr hs
  have hle : (∫ y, c * ψ y) ≤ ∫ y, B v y * ψ y := by
    refine integral_mono (density_integrable (f := fun _ => c) continuousOn_const ψ)
      (density_integrable (hc v) ψ) ?_
    intro y
    by_cases hy : y ∈ closedBall z r
    · exact mul_le_mul_of_nonneg_right (h y hy) (rho_nonneg hr (z-y))
    have hn : ψ y = 0 := outside_zero hr ball_subset_closedBall hy
    simp [hn]
  have hi := hle.trans (hb v ψ (fun y => rho_nonneg hr (z-y)))
  change (∫ y, c * rho r (z-y)) ≤ ∫ y, f y * traceDir v (reflectAt z (rho r)) y at hi
  rw [integral_const_mul,translated_one z hr,mul_one] at hi
  rw [trace_convolve hq hr]
  refine hi.trans_eq (integral_congr_ae (Eventually.of_forall ?_))
  intro y
  by_cases hy : y ∈ closedBall z r
  · simp only [he hy,trace_reflect (rho_smooth r)]
  have hn := trace_zero v (reflect_smooth (rho_smooth r) z)
    (show y ∉ tsupport (reflectAt z (rho r)) from mt (fun e => reflect_support z hr e) hy)
  rw [trace_reflect (rho_smooth r)] at hn
  simp only [trace_reflect (rho_smooth r),hn,mul_zero]

theorem kernel_order {B : H n → OneOne.Mat n}
    (hb : TraceLower Ω f (fun v y => (OneOne.h (B y) v v).re))
    (hc : ∀ v, ContinuousOn (fun y => (OneOne.h (B y) v v).re) Ω)
    (hh : ∀ y ∈ Ω, (B y).IsHermitian) (hq : LocallyIntegrable q MeasureTheory.volume)
    (hr : 0 < r) (hs : closedBall z r ⊆ Ω) (he : EqOn q f (closedBall z r))
    (hR : R.IsHermitian) (h : ∀ y ∈ closedBall z r, (B y - R).PosSemidef) :
    (Strict.matrix (smooth r q) z - R).PosSemidef := by
  have ht := (smooth_contDiff hr hq).contDiffAt (x := z) |>.of_le (m := 2) (by simp)
  apply (matrix_order_re (Plurisubharmonic.hermitian ht) hR).mpr
  intro v
  rw [← trace_eq ht,Complex.ofReal_re]
  exact trace_kernel hb hc hq hr hs he v fun y hy =>
    (matrix_order_re (hh y (hs hy)) hR).mp (h y hy) v

variable {b : A.Pure n} (g : Fundamental.Metric b) {ε : X → ℝ}

theorem base_continuous (a : L.Display) : ContinuousOn (a.baseMetric g).m a.domain := by
  intro u hu
  exact ContinuousAt.continuousWithinAt (continuousAt_pi.mpr fun i =>
    continuousAt_pi.mpr fun j => ((a.baseMetric g).smooth u hu i j).continuousAt)

theorem freeze (hc : Continuous ε) (a : L.Display) {w : H a.dim} (hw : w ∈ a.domain)
    (hd : d < ε (a.e.symm w)) :
    ∀ᶠ y in 𝓝 w, (lowerMatrix g ε a y - (d : ℂ) • (a.baseMetric g).m w).PosSemidef := by
  refine stable_on (g := fun _ => (a.baseMetric g).m w) (c := ε (a.e.symm w))
    a.domain.isOpen continuousOn_const (lowerMatrix_continuous g hc a)
    (fun _ _ => (a.baseMetric g).pos _ hw)
    (fun y hy => real_smul_hermitian ((a.baseMetric g).pos y hy).isHermitian _) hw ?_ hd
  rw [lowerMatrix,sub_self]
  exact Matrix.PosSemidef.zero

end ANNS.ChapterIII.MetricRegularization
