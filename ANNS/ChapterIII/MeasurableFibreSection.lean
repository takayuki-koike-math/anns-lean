module

public import ANNS.ChapterIII.FieldCoefficient
public import ANNS.ChapterIII.FibreTestRepresentation

/-! # ANNS III.2.113. Every L² representative has Lebesgue measurable chart coefficients -/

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
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

variable (P) (U : Opens X)

variable {P U}
open MeasureTheory HodgeVolume
variable {K : Set X}

variable (h : P.Metric)

open scoped InnerProductSpace
variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]


set_option backward.defeqAttrib.useBackward true
open GraphCore L2Existence
open scoped LinearPMap

open DisplayProbe
set_option maxRecDepth 4096

omit [T2Space X] in
theorem ae_in_display (a : P.Display) {Q : X → Prop} (hq : ∀ᵐ x ∂dV g,Q x) :
    ∀ᵐ z ∂MeasureTheory.volume.restrict (a.domain : Set _),Q (a.e.symm z) := by
  have ht := a.e.open_target.measurableSet
  have hm := ((factor_smooth g a.admitted).continuousOn.aemeasurable
    (μ := MeasureTheory.volume) ht).ennreal_ofReal
  have he := withDensity_absolutelyContinuous' hm (by
    filter_upwards [ae_restrict_mem ht] with z hz
    exact (ENNReal.ofReal_pos.mpr (factor_pos g a.admitted hz)).ne')
  have hl := ae_restrict_of_ae (s := a.e.source) hq
  rw [IsVolume.restrict_eq (dV_spec g) a.admitted,HodgeVolume.patch,HodgeVolume.weighted,restrict_withDensity ht] at hl
  refine ae_restrict_of_ae_restrict_of_subset (show (a.domain : Set _) ⊆ a.e.target from
    fun z hz ↦ hz.1) (he.ae_le (ae_of_ae_map ?_ hl))
  exact (a.e.continuousOn_symm.aemeasurable ht).mono_ac (withDensity_absolutelyContinuous _ _)

theorem Represents.coefficients {f : ∀ x,Fibre g h p q x} {u : L2Forms g h p q}
    (hf : Represents g h u f) : MeasurableCoefficients g h f := by
  obtain ⟨v,_,_,_,h₁⟩ := hf
  intro a i
  have hs := a.val.domain.isOpen.measurableSet
  have hm (l : ℕ) := ((coordinate_smooth a (v l) i).continuousOn.aemeasurable
    (μ := MeasureTheory.volume) hs).aestronglyMeasurable
  apply AEStronglyMeasurable.aemeasurable
  refine aestronglyMeasurable_of_tendsto_ae atTop hm ?_
  filter_upwards [ae_restrict_mem hs,ae_in_display g a.val h₁] with z hz ht
  let y : a.val.domain := ⟨z,hz⟩
  have he := ((coefficientAt g h a i y).continuous_of_finiteDimensional.tendsto
    (f (a.val.e.symm y))).comp ht.1
  change Tendsto (fun j ↦ coord i (coordinatesAt a y (v j))) atTop (𝓝 (fieldCoeff g h a f i y))
  rw [fieldCoeff_in]
  change Tendsto (fun j ↦ coefficientAt g h a i y
    (atFibre g h p q (a.val.e.symm y) (v j))) atTop
    (𝓝 (coefficientAt g h a i y (f (a.val.e.symm y)))) at he
  simpa only [coefficientAt_apply,coordinates_values] using he

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
