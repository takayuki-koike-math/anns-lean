module

public import ANNS.ChapterIII.GlobalSingularCurvature

/-! # ANNS III.2.112. Equality of almost-everywhere metrics tested on the fibre forms themselves -/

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

theorem definition_2_112 (k : L.SingularMetric) :
    h.Equivalent k ↔ ∀ a : L.Display,
      ∀ᵐ z ∂MeasureTheory.volume.restrict (a.domain : Set _),
        h.form (a.e.symm z) = k.form (a.e.symm z) := by
  constructor
  · intro he a
    have hb := (he a).trans (k.rebase_equivalent h.reference a).symm
    filter_upwards [hb] with z hz
    let y := a.e.symm z
    have hh : h.correction y = (k.rebase h.reference).correction y :=
      add_right_cancel (show h.correction y + h.reference.weight a y =
        (k.rebase h.reference).correction y + h.reference.weight a y from hz)
    ext v w : 2
    rw [← k.rebase_form h.reference,pair,pair,hh]
    rfl
  intro he a
  filter_upwards [he a,ae_restrict_mem a.domain.isOpen.measurableSet] with z hz ht
  have hr := h.frame_sq a (a.from_domain ht)
  rw [hz,k.frame_sq a (a.from_domain ht)] at hr
  exact neg_injective (Real.exp_injective (Complex.ofReal_injective hr.symm))

theorem form_class (k : L.SingularMetric) :
    (Quotient.mk (aeRelation L) h : AlmostEverywhere L) = Quotient.mk (aeRelation L) k ↔
      ∀ a : L.Display,∀ᵐ z ∂MeasureTheory.volume.restrict (a.domain : Set _),
        h.form (a.e.symm z) = k.form (a.e.symm z) :=
  Quotient.eq.trans (h.definition_2_112 k)

end SingularMetric

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
