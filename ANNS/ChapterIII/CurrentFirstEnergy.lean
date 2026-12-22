module

public import ANNS.ChapterIII.LineCurrentChange
public import ANNS.ChapterIII.FibreChartMeasure
public import ANNS.ChapterIII.IncreasingSequence

/-! # ANNS III.2.113. Entering the Hilbert space of the first regularizing metric -/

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

open MeasureTheory HodgeVolume
open scoped InnerProductSpace

variable (h : P.Metric)
set_option backward.defeqAttrib.useBackward true

variable (k l : P.Metric)
set_option maxRecDepth 4096

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]
open L2Existence
open scoped LinearPMap

variable {s : P.SingularMetric} {a : ℕ → P.Metric} {f : ∀ x,Fibre g h p q x}

theorem Represents.mass_ae {u : L2Forms g h p q} (hu : Represents g h u f)
    (s : P.SingularMetric) :
    singularMass g h s u =ᵐ[dV g] fieldMass g h s f := by
  filter_upwards [(represents_eq_iff g h (sectionOf_rep g h u) hu).mp rfl] with x hx
  rw [singularMass,fieldMass,hx]

omit [T2Space X] in
theorem field_sq_measurable (hm : Integrable (fieldMass g h s f) (dV g)) :
    AEStronglyMeasurable (fun x ↦ ‖f x‖ ^ 2) (dV g) := by
  apply (hm.aemeasurable.div (bundleWeight_measurable g h s)).aestronglyMeasurable.congr
  exact ae_of_all _ fun x ↦ by
    simp only [Pi.div_apply,fieldMass]
    exact mul_div_cancel_left₀ _ (bundleWeight_pos h s x).ne'

omit [T2Space X] in
theorem IncreasesTo.first_energy (ha : IncreasesTo g a s) {v : ∀ x,Fibre g (a 0) p q x}
    (hm : Integrable (fieldMass g (a 0) s v) (dV g)) :
    Integrable (fun x ↦ ‖v x‖ ^ 2) (dV g) := by
  apply hm.mono' (field_sq_measurable g (a 0) hm)
  filter_upwards [ha.below g 0] with x hx
  rw [ratio_self] at hx
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),fieldMass]
  exact le_mul_of_one_le_left (sq_nonneg _) hx

theorem realize_current (ha : IncreasesTo g a s) (hf : MeasurableCoefficients g h f)
    (hm : Integrable (fieldMass g h s f) (dV g)) :
    ∃ u : L2Forms g (a 0) p q,Represents g (a 0) u (transferField g h (a 0) f) ∧
      singularMass g (a 0) s u =ᵐ[dV g] fieldMass g h s f := by
  have hi := ha.first_energy g (v := transferField g h (a 0) f) (by
    rw [transferField_mass]
    exact hm)
  obtain ⟨u,hu⟩ := (represents_iff_coefficients g (a 0)).mpr
    ⟨transferField_measurable g h (a 0) hf,hi⟩
  exact ⟨u,hu,by simpa only [transferField_mass] using hu.mass_ae g (a 0) s⟩

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
