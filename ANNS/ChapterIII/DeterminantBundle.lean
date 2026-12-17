module

public import ANNS.ChapterIII.DeterminantAction
public import ANNS.ChapterIII.BundleReindex

/-! # ANNS pp.404,409. The top exterior power is a line bundle, including rank zero. -/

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

open BundleSections RankDescent ANNS.ChapterII.Ringed.Descent.Frame

namespace Exterior

open exteriorPower

def determinant : Object A 1 := ((coordinates P r).reindex (Nat.choose_self r)).object

def asExterior : (determinant P).data.Iso (bundle P r).data :=
  (coordinates P r).reindexIso (Nat.choose_self r)

theorem determinant_change {i j : P.I} (hi : x ∈ P.U i) (hj : x ∈ P.U j) (v : H 1) :
    (determinant P).data.read i x ((determinant P).data.write j x v) =
      (P.transition i j x).val.det • v := by
  let d := (coordinates P r).reindex (Nat.choose_self r)
  let e := (pack r r).trans (Coordinates.indexEquiv (Nat.choose_self r))
  change d.object.data.read i x (d.object.data.write j x v) = _
  rw [d.write_eq (i := j) hj,d.read_eq (i := i) hi]
  change e (exteriorPower.map r (P.read i x)
    (exteriorPower.map r (P.write j x) (e.symm v))) = _
  rw [top_change P hi hj,map_smul,LinearEquiv.apply_symm_apply]

theorem determinant_transition {i j : P.I} (hi : x ∈ P.U i) (hj : x ∈ P.U j) :
    ((determinant P).data.transition i j x).val 0 0 = (P.transition i j x).val.det := by
  have he := ((determinant P).data.transition_apply (i := i) (j := j) hi hj
    (Pi.single 0 1)).trans (determinant_change P hi hj _)
  simpa using congrFun he 0

end Exterior

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
