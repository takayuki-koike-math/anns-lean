module

public import ANNS.ChapterIII.BidegreeProjector
public import ANNS.ChapterIII.UnitaryHodgeLaplacian

/-! # ANNS III.2.124. Bidegree projections commute with simultaneous changes of coordinates and frames -/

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

open Bidegree.WithFrame.Connection

open AnalyticGeometry AnalyticGeometry.SpaceBundle
open scoped ComplexOrder ComplexConjugate Matrix
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
set_option maxHeartbeats 2080000

namespace Hodge
open MeasureTheory HodgeVolume
variable {P} {b : A.Pure n} (g : Fundamental.Metric b) (h : P.Metric)
    (u : P.IsUnitaryFlat)


variable {W : Opens (H n)}

def typeColumn (p q : ℕ) : Module.End ℂ (Column W r) where
  toFun v i := Bidegree.pick p q (v i)
  map_add' _ _ := funext fun _ ↦ map_add _ _ _
  map_smul' c v := funext fun i ↦ map_smul (Bidegree.pick p q) c (v i)

theorem part_type (p q : ℕ) (v : Column W r) : TypedColumn p q (typeColumn p q v) :=
  fun i ↦ pick_mem p q (v i)

theorem parts_sum {v : Column W r} (hv : ∀ i, v i ∈ totalDegree W k) :
    ∑ i : Fin (k+1), typeColumn i.val (k-i.val) v = v := by
  funext j
  rw [Finset.sum_apply]
  exact pick_sum (hv j)

theorem part_of_sum {v : Fin (k+1) → Column W r}
    (hv : ∀ i, TypedColumn i.val (k-i.val) (v i)) (i : Fin (k+1)) :
    typeColumn i.val (k-i.val) (∑ j, v j) = v i := by
  rw [map_sum,Finset.sum_eq_single i]
  · exact funext fun l ↦ pick_self (hv i l)
  · intro j _ he
    exact funext fun l ↦ pick_other (q := k - i.val) (fun e ↦ he (Fin.ext (congrArg Prod.fst e).symm)) (hv j l)
  · exact fun h ↦ (h (Finset.mem_univ i)).elim

theorem transform_part (a c : P.Display) (e : a.base ≤ c.base)
    {v : Column c.domain r} (hv : ∀ i, v i ∈ totalDegree c.domain k) (i : Fin (k+1)) :
    typeColumn i.val (k-i.val) (a.transform c e v) = a.transform c e (typeColumn i.val (k-i.val) v) := by
  have he := congrArg (a.transform c e) (parts_sum hv)
  rw [map_sum] at he
  conv_lhs => rw [← he]
  exact part_of_sum (fun j ↦ a.transform_degree c e (part_type j.val (k-j.val) v)) i

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
