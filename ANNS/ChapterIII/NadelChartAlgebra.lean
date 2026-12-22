module

public import ANNS.ChapterIII.NadelChartCriterion
public import ANNS.ChapterIII.DensitiesPositive

/-! # ANNS III.2.135. The chart coefficient condition is a module over smooth functions -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H 1) V)]

namespace Presentation

variable (P : Presentation A V 1)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

namespace Nadel

open MeasureTheory HodgeVolume
open scoped InnerProductSpace

variable (h : P.Metric)
set_option backward.defeqAttrib.useBackward true

variable (k l : P.Metric)
set_option maxRecDepth 4096


open Multiplier.Growth Plurisubharmonic Plurisubharmonic.Representation
variable {s : P.SingularMetric} {φ ε : X → ℝ} {χ : ℝ → ℝ}

open DisplayProbe
open LocalDolbeault Positivity TensorProduct




open scoped ENNReal


open _root_.ANNS.ChapterIII.ComplexGeometry.Multiplier
variable {C D : X → ℂ} {d : P.Display}


open Plurisubharmonic.PotentialCurrent LocalDolbeault.Patching
open AnalyticGeometry.Integration.Restriction


open WeightedIntegral
variable {G F : H d.dim → ℂ}


theorem ChartMass.zero (s : P.SingularMetric) (d : P.Display) : ChartMass s d 0 :=
  ⟨locallyIntegrableOn_zero,fun _ _ => near_zero⟩

theorem ChartMass.add (hF : ChartMass s d F) (hG : ChartMass s d G) :
    ChartMass s d (F+G) := by
  refine ⟨hF.1.add hG.1,fun z hz => ?_⟩
  let φ := (fun y => (s.weight d y : EReal)) ∘ d.e.symm
  have ht : AEMeasurable (fun y => EReal.exp (-φ y))
      (MeasureTheory.volume.restrict (d.domain : Set _)) := by
    have he : (fun y => EReal.exp (-φ y)) =
        fun y => ENNReal.ofReal (Real.exp (-(s.weight d ∘ d.e.symm) y)) := by
      funext y
      simp only [φ,Function.comp_apply,← EReal.coe_neg,EReal.exp_coe]
    rw [he]
    exact (Real.continuous_exp.measurable.comp_aemeasurable
      (s.local_L1 d).aestronglyMeasurable.aemeasurable.neg).ennreal_ofReal
  obtain ⟨S,hs,h₁⟩ := hF.2 z hz
  obtain ⟨T,ht',h₂⟩ := hG.2 z hz
  let V := S ⊓ T ⊓ d.domain
  have he : V ≤ d.domain := inf_le_right
  have hm : AEMeasurable (WeightedIntegral.density F φ)
      (MeasureTheory.volume.restrict (V : Set _)) :=
    ((hF.1.aestronglyMeasurable.aemeasurable.norm.pow_const 2).ennreal_ofReal.mul ht).mono_measure
      (Measure.restrict_mono he le_rfl)
  refine ⟨V,⟨⟨hs,ht'⟩,hz⟩,finite_domination (C := 2)
    (G := fun y => WeightedIntegral.density F φ y + WeightedIntegral.density G φ y)
    ?_ (Eventually.of_forall (Multiplier.density_add φ F G))⟩
  rw [lintegral_add_left' hm]
  exact ENNReal.add_lt_top.mpr
    ⟨lt_of_le_of_lt (lintegral_mono_set (show (V : Set (H d.dim)) ⊆ (S : Set (H d.dim)) from fun _ h => h.1.1)) h₁,
     lt_of_le_of_lt (lintegral_mono_set (show (V : Set (H d.dim)) ⊆ (T : Set (H d.dim)) from fun _ h => h.1.2)) h₂⟩

theorem ChartMass.mul (hF : ChartMass s d F) (hG : ContinuousOn G d.domain) :
    ChartMass s d (F*G) := by
  refine ⟨hF.1.mul_continuousOn hG d.domain.isOpen.isLocallyClosed,fun z hz => ?_⟩
  rw [mul_comm F G]
  exact (hF.2 z hz).mul (hG.continuousAt (d.domain.isOpen.mem_nhds hz))

theorem ChartMass.smul (hF : ChartMass s d F) (t : ℂ) : ChartMass s d (t • F) := by
  rw [show t • F = F * (fun _ => t) by funext z; exact mul_comm t (F z)]
  exact hF.mul continuousOn_const


end Nadel

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
