module

public import ANNS.ChapterIII.ReflectedTrace

/-! # ANNS III.2.82. Commuting two mollifications of an arbitrary locally integrable function. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.Representation

open Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical

open MeasureTheory Metric Function ComplexTangent Bidegree TopologicalSpace CompactlySupportedContinuousMap
open scoped Topology ENNReal ContDiff CompactlySupported ComplexOrder ComplexConjugate

open Positivity OneOne Levi Hypersurface Jet MeasureCoefficients TensorProduct Complex
open scoped TensorProduct

variable {n : ℕ} {Ω : Opens (H n)} {f : H n → ℝ} {x v : H n}

open Mollifier
open scoped Convolution
variable {s t r : ℝ} {g : H n → ℝ} {u : H n → WithBot ℝ} {V U : Set (H n)}

open ContinuousLinearMap

theorem convolve_assoc (hf : LocallyIntegrable f volume) (hs : 0 < s) (ht : 0 < t) :
    smooth t (smooth s f) = (f ⋆[lsmul ℝ ℝ] (rho s ⋆[lsmul ℝ ℝ] rho t)) := by
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := lsmul ℝ ℝ
  let M := ContinuousLinearMap.mul ℝ ℝ
  have cs := rho_compact (n := n) hs
  have ct := rho_compact (n := n) ht
  have us := (rho_smooth (n := n) s).continuous
  have ut := (rho_smooth (n := n) t).continuous
  have li := us.norm.locallyIntegrable (μ := MeasureTheory.volume)
  rw [smooth_as_right t,smooth_as_right s]
  funext x
  apply convolution_assoc L L L L (fun x y z ↦ mul_assoc x y z)
    hf.aestronglyMeasurable us.aestronglyMeasurable ut.aestronglyMeasurable
  · exact Eventually.of_forall (cs.convolutionExists_right L hf us)
  · exact Eventually.of_forall (ct.norm.convolutionExists_right M li ut.norm)
  · exact (cs.norm.convolution M ct.norm).convolutionExists_right M
      (fun y ↦ by obtain ⟨U,hU,hi⟩ := hf y; exact ⟨U,hU,hi.norm⟩)
      (ct.norm.continuous_convolution_right M li ut.norm) x

theorem smooth_commute (hf : LocallyIntegrable f volume) (hs : 0 < s) (ht : 0 < t) :
    smooth t (smooth s f) = smooth s (smooth t f) := by
  rw [convolve_assoc hf hs ht,convolve_assoc hf ht hs]
  have he : (rho (n := n) t ⋆[lsmul ℝ ℝ] rho s) = (rho s ⋆[lsmul ℝ ℝ] rho t) :=
    smooth_as_right t (rho s)
  rw [he]

theorem commute_limit (hf : LocallyIntegrable f volume) (hs : 0 < s) (x : H n) :
    Tendsto (fun t ↦ smooth s (smooth t f) x) (𝓝[>] 0) (𝓝 (smooth s f x)) := by
  have hc := (smooth_contDiff hs hf).continuous
  apply (tendsto_at hc.aestronglyMeasurable hc.continuousAt).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [smooth_commute hf hs ht]

theorem psh_smoothed_on (hf : LocallyIntegrable g volume) (hp : nonnegativeTrace Ω f)
    (hs : 0 < s) (ho : IsOpen V) (h : Room V s U) (hu : U ⊆ Ω) (heq : EqOn g f U) :
    Psh V (Plane.ofReal (smooth s g)) := by
  apply (smooth_criterion ho ((smooth_contDiff hs hf).of_le (by simp)).contDiffOn).mpr
  exact fun x hx ↦ weak_smooth_point hf hp hs ((h x hx).trans hu) (heq.mono (h x hx))

end ANNS.ChapterIII.Plurisubharmonic.Representation
