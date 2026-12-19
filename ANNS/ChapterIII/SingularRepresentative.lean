module

public import ANNS.ChapterIII.CoordinateNullSets
public import ANNS.ChapterIII.SingularCurvatureTransition

/-! # ANNS III.2.112. The plurisubharmonic representative of a frame weight and its a.e. formula in every chart -/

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

open Bidegree.WithFrame.Connection

open MeasureTheory Plurisubharmonic
open scoped ComplexOrder ComplexConjugate

variable {L : Presentation A V 1} 
namespace SingularMetric

variable (h : L.SingularMetric) (a b : L.Display)


open Plurisubharmonic.PotentialCurrent Plurisubharmonic.Representation
open Atlas.Potential
open AnalyticGeometry.Integration.Lelong (CoeffCurrent)
variable {U W : Opens X} {c : Chart X}
set_option backward.defeqAttrib.useBackward true

variable {u v : X → WithBot ℝ}

structure RepresentsWeight (u : X → WithBot ℝ) : Prop where
  valid : Valid A a.base u
  ae : u ∘ a.e.symm =ᵐ[MeasureTheory.volume.restrict (a.domain : Set _)]
    Plane.ofReal (h.weight a ∘ a.e.symm)

theorem RepresentsWeight.coords (hr : h.RepresentsWeight a u) (hc : A.Admits c)
    (hu : U ≤ a.base) (hs : (U : Set X) ⊆ c.e.source) :
    RepOn (region c U) (h.weight a ∘ c.e.symm) (u ∘ c.e.symm) := by
  refine ⟨psh_coords hc (hr.valid.mono hu).psh,?_⟩
  exact ae_change a.admitted hc (fun _ hz ↦ a.source (hu hz)) hs
    (p := fun x ↦ u x = (h.weight a x : WithBot ℝ))
    (ae_restrict_of_ae_restrict_of_subset (region_le a.chart hu) hr.ae)

theorem weight_iff :
    nonnegativeTrace a.domain (h.weight a ∘ a.e.symm) ↔ ∃ u,h.RepresentsWeight a u := by
  rw [weak_iff (h.local_L1 a)]
  refine ⟨?_,fun ⟨u,hu⟩ ↦ ⟨_,hu.coords h a a.admitted le_rfl (fun _ hx ↦ a.source hx)⟩⟩
  rintro ⟨w,hw⟩
  let u := w ∘ a.e
  have he : EqOn (u ∘ a.e.symm) w a.domain := fun _ hz ↦ congrArg w (a.e.right_inv hz.1)
  have hr : RepOn a.domain (h.weight a ∘ a.e.symm) (u ∘ a.e.symm) :=
    ⟨hw.psh.congr a.domain.isOpen he.symm,
      EventuallyEq.trans ((ae_restrict_mem a.domain.isOpen.measurableSet).mono (fun _ hz ↦ he hz)) hw.ae⟩
  refine ⟨u,⟨?_,?_⟩,hr.ae⟩
  · exact fun y hy ↦ (psh_iff a.admitted (a.source hy)).mpr
      ⟨_,a.domain.isOpen,a.to_domain hy,hr.psh⟩
  have hf : ∀ᵐ z ∂MeasureTheory.volume.restrict (a.domain : Set _),
      u (a.e.symm z) ≠ ⊥ :=
    hr.ae.mono (fun _ hz ↦ ne_of_eq_of_ne hz WithBot.coe_ne_bot)
  intro y hy
  exact (closure_coords (a.source hy)).mp (dense_finite a.domain.isOpen hf (a.to_domain hy))

theorem RepresentsWeight.unique (hu : h.RepresentsWeight a u) (hv : h.RepresentsWeight a v) :
    EqOn u v a.base :=
  hu.valid.psh.unique_coords hv.valid.psh a.base.isOpen
    (fun _ hx ↦ ⟨_,a.admitted,a.source hx,hu.ae.trans hv.ae.symm⟩)

end SingularMetric

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
