module

public import ANNS.ChapterIII.CoefficientGram

/-! # ANNS III.2.113. Passing from chart measurability to global measurability in any bundle rank -/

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
theorem volume_on_display (a : P.Display) :
    (dV g).restrict (a.base : Set X) =
      ((HodgeVolume.weighted g a.e).restrict (a.domain : Set _)).map a.e.symm := by
  have he : (a.base : Set X) ⊆ a.e.source := fun _ hz ↦ a.source hz
  have ht := a.e.open_target.measurableSet
  rw [← Measure.restrict_restrict_of_subset he, IsVolume.restrict_eq (dV_spec g) a.admitted,
    HodgeVolume.patch,Measure.restrict_map_of_aemeasurable
      (a.e.continuousOn_symm.aemeasurable ht) a.base.isOpen.measurableSet,
    Measure.restrict_restrict' ht,inter_comm]
  rfl

omit [T2Space X] in
theorem in_displays_measurable {B : Type*} [MeasurableSpace B] {f : X → B}
    (P : Presentation A V r)
    (hf : ∀ a : P.Display,AEMeasurable (f ∘ a.e.symm)
      (MeasureTheory.volume.restrict (a.domain : Set _))) :
    AEMeasurable f (dV g) := by
  obtain ⟨D,hd,he⟩ := isLindelof_univ.elim_countable_subcover
    (fun a : P.Display ↦ (a.base : Set X)) (fun a ↦ a.base.isOpen)
    (fun x _ ↦ mem_iUnion.mpr (P.displays_cover x))
  have := hd.to_subtype
  have ha (a : P.Display) : AEMeasurable f ((dV g).restrict (a.base : Set X)) := by
    have hm := (a.e.continuousOn.mono (t := (a.base : Set X))
      (fun _ hx ↦ a.source hx)).aemeasurable (μ := dV g) a.base.isOpen.measurableSet
    have hi := (a.e.continuousOn_symm.mono (t := (a.domain : Set _))
      (show (a.domain : Set _) ⊆ a.e.target from fun _ hz ↦ hz.1)).aemeasurable (μ := HodgeVolume.weighted g a.e)
        a.domain.isOpen.measurableSet
    have hx : ((dV g).restrict (a.base : Set X)).map a.e =
        (HodgeVolume.weighted g a.e).restrict (a.domain : Set _) := by
      rw [volume_on_display g a] at hm ⊢
      rw [hm.map_map_of_aemeasurable hi]
      refine Eq.trans (Measure.map_congr (g := id) ?_) Measure.map_id
      filter_upwards [ae_restrict_mem a.domain.isOpen.measurableSet] with z hz
      exact a.e.right_inv hz.1
    have hc : ((dV g).restrict (a.base : Set X)).map a.e ≪
        MeasureTheory.volume.restrict (a.domain : Set _) := by
      rw [hx]
      exact (withDensity_absolutelyContinuous _ _).restrict _
    apply (((hf a).mono_ac hc).comp_aemeasurable hm).congr
    filter_upwards [ae_restrict_mem a.base.isOpen.measurableSet] with x hx'
    simp only [Function.comp_apply,a.e.left_inv (a.source hx')]
  have hh := AEMeasurable.iUnion (f := f) (μ := dV g)
    (s := fun a : D ↦ (a.val.base : Set X)) (fun a ↦ ha a.val)
  rw [biUnion_eq_iUnion] at he
  rwa [eq_univ_of_univ_subset he, Measure.restrict_univ] at hh

omit [T2Space X] in
theorem MeasurableCoefficients.test_measurable {f : ∀ x,Fibre g h p q x}
    (hf : MeasurableCoefficients g h f) : TestMeasurable g h f :=
  fun v ↦ (in_displays_measurable g P
    (fun a ↦ pairing_chart_measurable g h ⟨a,le_top⟩ hf v)).aestronglyMeasurable

theorem represents_iff_coefficients {f : ∀ x,Fibre g h p q x} :
    (∃ u : L2Forms g h p q,Represents g h u f) ↔
      MeasurableCoefficients g h f ∧ Integrable (fun x ↦ ‖f x‖ ^ 2) (dV g) := by
  constructor
  · rintro ⟨u,hu⟩
    exact ⟨hu.coefficients g h,(hu.square g h).1⟩
  rintro ⟨hf,hi⟩
  exact (represents_iff g h).2 ⟨hf.test_measurable g h,hi⟩

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
