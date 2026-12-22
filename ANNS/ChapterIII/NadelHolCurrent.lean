module

public import ANNS.ChapterIII.NadelReadBasis
public import ANNS.ChapterIII.KernelNaturality
public import ANNS.ChapterIII.BundleCurrentKernel
public import ANNS.ChapterIII.CoefficientDifferentiation

/-! # ANNS III.2.135. The holomorphic current and its scalar densities -/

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




open BundleSections RankDescent ANNS.ChapterII.Ringed.Descent.Frame
variable {W : X → Type} [∀ y, AddCommGroup (W y)] [∀ y,Module ℂ (W y)]
    [TopologicalSpace (TotalSpace (H r) W)] {Q : Presentation A W r}
    (E : P.Encoding Q p) (d : P.Display)


def holCurrent (U : Opens X) : sec Q.sheaf U →+ P.CurrentForm U p 0 where
  toFun v := P.embedForm U p 0 (E.sections U v).val
  map_zero' := by rw [map_zero]; exact map_zero _
  map_add' u v := by rw [map_add]; exact map_add _ _ _

theorem hol_closed (v : sec Q.sheaf U) : P.currentDbar U p 0 (holCurrent E U v) = 0 := by
  change P.currentDbar U p 0 (P.embedForm U p 0 (E.sections U v).val) = _
  rw [P.embedForm_dbar,LinearMap.mem_ker.mp (E.sections U v).property,map_zero]

theorem hol_injective (U : Opens X) : Injective (holCurrent E U) :=
  (P.embedForm_injective U p 0).comp (Subtype.val_injective.comp (E.sections U).injective)

theorem hol_onto {t : P.CurrentForm U p 0} (ht : P.currentDbar U p 0 t = 0) :
    ∃ v,holCurrent E U v = t := by
  obtain ⟨u,⟨hu,he⟩,_⟩ := P.current_kernel_zero t ht
  refine ⟨(E.sections U).symm ⟨u,hu⟩,?_⟩
  change P.embedForm U p 0 (E.sections U _).val = _
  rw [AddEquiv.apply_symm_apply]
  exact he

theorem hol_restrict (i : T ≤ U) (v : sec Q.sheaf U) :
    holCurrent E T (resM i v) = P.restrictCurrent p 0 i (holCurrent E U v) := by
  change P.embedForm T p 0 (E.sections T (Q.predicate.restrict i v)).val =
    P.restrictCurrent p 0 i (P.embedForm U p 0 (E.sections U v).val)
  rw [E.sections_restrict,P.embedForm_restrict]

variable (ha : E.adapted d)

def formScalar (k : d.base ≤ U) (v : sec Q.sheaf U) (i : Slot d.dim 1 p 0) :
    Scalar d.domain :=
  readCoeff i.2.1 i.2.2 ((E.sections U v).val.val ⟨d,k⟩ i.1)

theorem scalar_current (k : d.base ≤ U) (v : sec Q.sheaf U) (i : Slot d.dim 1 p 0) :
    readCoeff i.2.1 i.2.2 ((holCurrent E U v).val ⟨d,k⟩ i.1) =
      regular MeasureTheory.volume d.domain (formScalar E d k v i).val := by
  exact (component_map (smoothDistr d.domain)
    ((exteriorBasis d.dim).coord (code i.2.1 i.2.2)) ((E.sections U v).val.val ⟨d,k⟩ i.1))

def readFunc (k : d.base ≤ U) (v : sec Q.sheaf U) (i : Slot d.dim 1 p 0) : A.Ring d.base :=
  (readBasis E d ha).readMap le_rfl (resM k v) i

theorem scalar_value (k : d.base ≤ U) (v : sec Q.sheaf U) (i : Slot d.dim 1 p 0) :
    EqOn (formScalar E d k v i).val (Atlas.extend (readFunc E d ha k v i) ∘ d.e.symm) d.domain := by
  intro z hz
  have hx := d.from_domain hz
  rw [Function.comp_apply,Multiplier.extend_at _ hx]
  have he := E.realize_apply (Q.fromSheaf U v) d hx (k hx) i.1
  rw [Form.point_eq _ _ k hx,Display.atPoint,d.e.right_inv hz.1] at he
  exact (component_eval ((E.sections U v).val.val ⟨d,k⟩ i.1)
    ((exteriorBasis d.dim).coord (code i.2.1 i.2.2)) z).trans
    (congrArg ((exteriorBasis d.dim).coord (code i.2.1 i.2.2)) he)


end Nadel

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
