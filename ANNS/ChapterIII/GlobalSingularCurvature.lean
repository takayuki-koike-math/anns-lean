module

public import ANNS.ChapterIII.PositiveSingularWeights

/-! # ANNS III.2.112. The global positive current of III.2.100 attached to a semipositive singular metric -/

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

variable (hp : h.Semipositive)

def weightData (d : X → L.Display) (hd : ∀ x,x ∈ (d x).base) (hp : h.Semipositive) :
    Data A where
  domain x := (d x).base
  center := hd
  function x := h.pshWeight (d x) hp
  valid x := (h.represents_weight (d x) hp).valid
  compat p q _ := (h.represents_weight (d p) hp).compat h (d p) (d q)
    (h.represents_weight (d q) hp)

def globalCurvature (hp : h.Semipositive) : Global A :=
  (h.weightData (fun x ↦ (L.displays_cover x).choose)
    (fun x ↦ (L.displays_cover x).choose_spec) hp).toGlobal

theorem globalCurvature_eq (d : X → L.Display) (hd : ∀ x,x ∈ (d x).base) :
    h.globalCurvature hp = (h.weightData d hd hp).toGlobal := by
  apply global_eq.mpr
  intro x
  let c := (L.displays_cover x).choose
  exact (h.represents_weight c hp).compat h c (d x) (h.represents_weight (d x) hp)
    (L.displays_cover x).choose_spec (hd x)

theorem Equivalent.weight_eq {k : L.SingularMetric} (he : h.Equivalent k) (hk : k.Semipositive) :
    EqOn (h.pshWeight a hp) (k.pshWeight a hk) a.base := by
  refine (h.represents_weight a hp).unique h a ⟨(k.represents_weight a hk).valid,?_⟩
  refine (k.represents_weight a hk).ae.trans ?_
  filter_upwards [he a] with z hz
  exact congrArg (fun t : ℝ ↦ (t : WithBot ℝ)) hz.symm

theorem Equivalent.global_eq {k : L.SingularMetric} (he : h.Equivalent k) (hk : k.Semipositive) :
    h.globalCurvature hp = k.globalCurvature hk := by
  apply Atlas.Potential.global_eq.mpr
  intro x
  let c := (L.displays_cover x).choose
  have hc : x ∈ c.base := (L.displays_cover x).choose_spec
  refine ⟨fun _ ↦ 0,?_⟩
  filter_upwards [c.base.isOpen.mem_nhds hc] with y hy
  refine ⟨?_,?_⟩
  · simpa using (h.reference.weight_shift c c y ⟨hy,hy⟩)
  change h.pshWeight c hp y = k.pshWeight c hk y + ((0 : ℝ) : WithBot ℝ)
  rw [he.weight_eq h c hp hk hy,WithBot.coe_zero,add_zero]

end SingularMetric

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
