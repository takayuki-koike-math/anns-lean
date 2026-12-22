module

public import ANNS.ChapterIII.FibreChartMeasure

/-! # ANNS III.2.113. The pointwise energy of a measurable current in a chart -/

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

variable (a : P.Inside ⊤)

omit [T2Space X] in
theorem energy_in_chart {F : X → ℝ} (hi : Integrable F (dV g)) :
    IntegrableOn (fun z ↦ factor g a.val.e z * F (a.val.e.symm z))
      (a.val.domain : Set _) MeasureTheory.volume := by
  have hs := a.val.domain.isOpen.measurableSet
  have ht : (a.val.domain : Set _) ⊆ a.val.e.target := fun _ hz ↦ hz.1
  have hf := ((factor_smooth g a.val.admitted).continuousOn.mono ht).aemeasurable
    (μ := MeasureTheory.volume) hs
  have he : Integrable F ((dV g).restrict (a.val.base : Set X)) := hi.integrableOn
  rw [volume_on_display g a.val] at he
  have hh := he.comp_aemeasurable ((a.val.e.continuousOn_symm.mono ht).aemeasurable hs)
  rw [HodgeVolume.weighted,restrict_withDensity hs,
    integrable_withDensity_iff_integrable_smul₀' hf.ennreal_ofReal
      (ae_of_all _ (fun _ ↦ ENNReal.ofReal_lt_top))] at hh
  apply hh.congr
  filter_upwards [ae_restrict_mem hs] with z hz
  simp only [ENNReal.toReal_ofReal (factor_pos g a.val.admitted (ht hz)).le,
    Function.comp_apply,smul_eq_mul]

omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X] in
theorem field_coeff_bound (p q : ℕ) {S : Set (H a.val.dim)} (hs : IsCompact S)
    (he : S ⊆ a.val.domain) :
    ∃ C : ℝ,0 ≤ C ∧ ∀ z ∈ S,∀ f : ∀ x,Fibre g h p q x,
      ∀ i : Slot a.val.dim r p q,‖fieldCoeff g h a f i z‖ ^ 2 ≤
        C * (factor g a.val.e z * ‖f (a.val.e.symm z)‖ ^ 2) := by
  have hi := hs.image_of_continuousOn (a.val.e.continuousOn_symm.mono
    (show S ⊆ a.val.e.target from fun _ hx ↦ (he hx).1))
  have hb : a.val.e.symm '' S ⊆ a.val.base := by
    rintro _ ⟨z,hz,rfl⟩
    exact (he hz).2
  obtain ⟨C,hC,hv⟩ := coordinates_bound g h (a := a) p q hi hb
  refine ⟨C,hC,fun z hz f i ↦ ?_⟩
  let w : a.val.domain := ⟨z,he hz⟩
  change ‖fieldCoeff g h a f i w‖ ^ 2 ≤ C * (factor g a.val.e w * ‖f (a.val.e.symm w)‖ ^ 2)
  rw [fieldCoeff_in]
  obtain ⟨v,hv'⟩ := atFibre_onto g h p q _ (f (a.val.e.symm w))
  rw [← hv',coefficientAt_apply,atFibre_norm_sq]
  exact hv v z (he hz) (mem_image_of_mem _ hz) i

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
