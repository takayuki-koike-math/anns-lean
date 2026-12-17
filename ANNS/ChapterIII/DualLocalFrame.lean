module

public import ANNS.ChapterIII.DualSheaf
public import ANNS.ChapterIII.HolomorphicFrame

/-! # ANNS III.2.14. Evaluation on a local basis and its dual basis. -/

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

namespace Dual

variable {i : P.I}

theorem read_basis (y : P.U i) (j : Fin r) :
    P.read i y.val ((P.localFrame i).basis y j) = Pi.single j 1 :=
  (P.read_write y.property ((Pi.basisFun ℂ (Fin r)) j)).trans
    (Pi.basisFun_apply _ _ _)

theorem read_dual (y : P.U i) (j : Fin r) (v : V y.val) :
    apply (V := V) y.val (((bundle P).data.localFrame i).basis y j) v =
      P.read i y.val v j := by
  rw [apply,← pairing P (i := i) y.property,read_basis]
  simp

theorem dual_basis (y : P.U i) (j l : Fin r) :
    apply (V := V) y.val (((bundle P).data.localFrame i).basis y j)
      ((P.localFrame i).basis y l) = if j = l then 1 else 0 := by
  rw [read_dual,read_basis,Pi.single_apply]

end Dual

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
