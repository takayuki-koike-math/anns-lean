module

public import ANNS.ChapterIII.SingularChangeReference
public import ANNS.ChapterIII.IntegrableHessian
public import ANNS.ChapterIII.TransportAtlasCurrents

/-! # ANNS III.2.112. Local integrability in arbitrary admitted coordinates, metric representatives modulo null sets -/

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

theorem weight_coords (hc : A.Admits c) (hu : U ≤ a.base) (hs : (U : Set X) ⊆ c.e.source) :
    L1 (region c U) (h.weight a ∘ c.e.symm) := by
  let b : L.Display := ⟨c,hc,a.T,a.frame,U,fun _ hz ↦ hs hz,hu.trans a.valid⟩
  exact h.local_L1 b

theorem L1_coordinates (hc : A.Admits c) (hu : U ≤ a.base) :
    L1 (region c U) (h.weight a ∘ c.e.symm) := by
  let S : Opens X := U ⊓ ⟨c.e.source,c.e.open_source⟩
  have he : region c S = region c U := by
    ext z
    exact ⟨fun hz ↦ ⟨hz.1,hz.2.1⟩,fun hz ↦ ⟨hz.1,hz.2,c.e.map_target hz.1⟩⟩
  rw [← he]
  exact h.weight_coords a hc (inf_le_left.trans hu) (fun _ hz ↦ hz.2)

def Equivalent (k : L.SingularMetric) : Prop :=
  ∀ a : L.Display, h.weight a ∘ a.e.symm =ᵐ[MeasureTheory.volume.restrict (a.domain : Set _)]
    k.weight a ∘ a.e.symm

theorem rebase_equivalent (g : L.Metric) : (h.rebase g).Equivalent h := by
  intro a
  filter_upwards [ae_restrict_mem a.domain.isOpen.measurableSet] with z hz
  exact h.rebase_weight a g (a.from_domain hz)

def aeRelation (L : Presentation A V 1) : Setoid L.SingularMetric where
  r := Equivalent
  iseqv := ⟨fun _ _ ↦ EventuallyEq.rfl,fun e a ↦ (e a).symm,fun e d a ↦ (e a).trans (d a)⟩

abbrev AlmostEverywhere (L : Presentation A V 1) := Quotient (aeRelation L)

theorem Equivalent.coords {h k : L.SingularMetric} (he : h.Equivalent k)
    (hc : A.Admits c) (hu : U ≤ a.base) (hs : (U : Set X) ⊆ c.e.source) :
    h.weight a ∘ c.e.symm =ᵐ[MeasureTheory.volume.restrict (region c U : Set _)]
      k.weight a ∘ c.e.symm :=
  he ⟨c,hc,a.T,a.frame,U,fun _ hz ↦ hs hz,hu.trans a.valid⟩

end SingularMetric

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
