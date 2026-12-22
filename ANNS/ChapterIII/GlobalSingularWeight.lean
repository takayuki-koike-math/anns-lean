module

public import ANNS.ChapterIII.DisplayNullTransfer
public import ANNS.ChapterIII.SingularWeightCoordinates

/-! # ANNS III.2.112. Measurability and equality almost everywhere for the global multipliers -/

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

set_option maxRecDepth 4096
variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]

omit [MeasurableSpace X] [BorelSpace X] in
theorem countable_displays (P : Presentation A V 1) :
    ∃ D : Set P.Display,D.Countable ∧ (⋃ a ∈ D,(a.base : Set X)) = univ := by
  obtain ⟨D,hd,he⟩ := isLindelof_univ.elim_countable_subcover
    (fun a : P.Display ↦ (a.base : Set X)) (fun a ↦ a.base.isOpen)
    (fun x _ ↦ mem_iUnion.mpr (P.displays_cover x))
  exact ⟨D,hd,eq_univ_of_univ_subset he⟩

theorem ae_displays (P : Presentation A V 1) {p : X → Prop}
    (hp : ∀ a : P.Display,∀ᵐ z ∂MeasureTheory.volume.restrict (a.domain : Set _),
       p (a.e.symm z)) : ∀ᵐ x ∂dV g,p x := by
  obtain ⟨D,hd,he⟩ := countable_displays P
  have hh := (ae_restrict_biUnion_iff (μ := dV g) (fun a : P.Display ↦ (a.base : Set X)) hd p).mpr
    (fun a _ ↦ display_ae g a (hp a))
  rwa [he,Measure.restrict_univ] at hh

theorem correction_measurable (s : P.SingularMetric) : AEMeasurable s.correction (dV g) := by
  obtain ⟨D,hd,he⟩ := countable_displays P
  have := hd.to_subtype
  have hh := AEMeasurable.iUnion (f := s.correction) (μ := dV g)
    (s := fun a : D ↦ (a.val.base : Set X)) (fun a ↦ display_measurable g a.val
      (s.integrable a.val).aestronglyMeasurable.aemeasurable)
  rw [biUnion_eq_iUnion] at he
  rwa [he,Measure.restrict_univ] at hh

theorem bundleWeight_measurable (s : P.SingularMetric) :
    AEMeasurable (bundleWeight h s) (dV g) :=
  Real.continuous_exp.measurable.comp_aemeasurable (correction_measurable g (s.rebase h)).neg

theorem bundleWeight_ae {s t : P.SingularMetric} (he : s.Equivalent t) :
    bundleWeight h s =ᵐ[dV g] bundleWeight h t := by
  apply ae_displays g P
  intro a
  have hf : (s.rebase h).Equivalent (t.rebase h) := fun b ↦
    (s.rebase_equivalent h b).trans ((he b).trans (t.rebase_equivalent h b).symm)
  filter_upwards [hf a] with z hz
  exact congrArg (fun v : ℝ ↦ Real.exp (-v)) (add_right_cancel
    (show (s.rebase h).correction (a.e.symm z) + h.weight a (a.e.symm z) =
      (t.rebase h).correction (a.e.symm z) + h.weight a (a.e.symm z) from hz))

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
