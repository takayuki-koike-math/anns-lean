module

public import ANNS.ChapterIII.MetricGoodPoints
public import ANNS.ChapterIII.IncreasingSequence

/-! # ANNS III.2.113. Increasing smooth Hermitian metrics from a semipositive singular metric. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2140000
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
open HodgeVolume

/-- Change a smooth reference by a globally defined smooth relative weight. -/
def weighted (h : L.Metric) (f : X → ℝ)
    (hf : ∀ a : L.Display, ContDiffOn ℝ ∞ (f ∘ a.e.symm) a.domain) : L.Metric where
  form x := (Real.exp (-f x) : ℂ) • h.form x
  symm x u v := by
    change (Real.exp (-f x) : ℂ) * h.form x u v =
      conj ((Real.exp (-f x) : ℂ) * h.form x v u)
    rw [map_mul, Complex.conj_ofReal, h.symm]
  pos x u hu := mul_pos (Complex.pos_iff.mpr ⟨Real.exp_pos _,rfl⟩) (h.pos x u hu)
  smooth a i j :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn (hf a).neg.exp).mul (h.smooth a i j)

theorem weighted_apply (h : L.Metric) (f : X → ℝ)
    (hf : ∀ a : L.Display, ContDiffOn ℝ ∞ (f ∘ a.e.symm) a.domain)
    (a : L.Display) (ha : x ∈ a.base) :
    (weighted h f hf).weight a x = f x + h.weight a x := by
  have he : (weighted h f hf).lengthSq a x = Real.exp (-f x) * h.lengthSq a x := by
    change ((Real.exp (-f x) : ℂ) * h.form x (a.basisVector x 0) (a.basisVector x 0)).re = _
    simp only [Metric.lengthSq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul,sub_zero]
  rw [Metric.weight,he,Real.log_mul (Real.exp_pos _).ne' (h.lengthSq_pos a ha).ne',
    Real.log_exp,Metric.weight]
  ring

namespace Assembly

variable {s : L.SingularMetric} (a : Assembly s)

def metrics (j : ℕ) : L.Metric :=
  weighted s.reference (a.combined j) (a.combined_smooth j)

theorem weights (j : ℕ) (d : L.Display) (hx : x ∈ d.base) :
    (a.metrics j).weight d x = a.combined j x + s.reference.weight d x :=
  weighted_apply _ _ _ d hx

theorem ref_psi (j : ℕ) (x : X) : s.reference.ψ (a.metrics j) x = a.combined j x := by
  obtain ⟨d,hd⟩ := L.displays_cover x
  rw [Metric.psi_apply _ _ d hd,a.weights j d hd,add_sub_cancel_right]

theorem ratio_eq (i j : ℕ) (x : X) : (a.metrics i).ratio (a.metrics j) x =
    Real.exp (-(a.combined j x - a.combined i x)) := by
  obtain ⟨d,hd⟩ := L.displays_cover x
  rw [← Metric.exp_psi,Metric.psi_apply _ _ d hd,a.weights i d hd,a.weights j d hd,
    add_sub_add_right_eq_sub]

theorem lighter (hp : s.Semipositive) {i j : ℕ} (h : i ≤ j) :
    Lighter (a.metrics i) (a.metrics j) := by
  intro x
  rw [a.ratio_eq,Real.exp_le_one_iff]
  exact neg_nonpos.mpr (sub_nonneg.mpr (a.combined_anti hp x h))

theorem bundleWeight_eq (i : ℕ) (x : X) :
    Hodge.bundleWeight (a.metrics i) s x =
      Real.exp (-(s.correction x - a.combined i x)) := by
  change Real.exp (-(s.correction x - s.reference.ψ (a.metrics i) x)) = _
  rw [ref_psi]

variable {b : A.Pure n} (g : Fundamental.Metric b)
    [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]

theorem increases (hp : s.Semipositive) : IncreasesTo g a.metrics s := by
  refine ⟨fun _ _ hij => a.lighter hp hij,?_⟩
  filter_upwards [a.regular_ae g] with x hx
  simp only [a.ratio_eq,a.bundleWeight_eq]
  exact ((a.combined_limit hx).sub_const (a.combined 0 x)).neg.rexp

end Assembly

theorem increasing_approximation {b : A.Pure n} (g : Fundamental.Metric b)
    [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]
    (s : L.SingularMetric) (hp : s.Semipositive) : ∃ h, IncreasesTo g h s := by
  obtain ⟨a⟩ := assemble b s hp
  exact ⟨_,a.increases g hp⟩

end ANNS.ChapterIII.MetricRegularization


