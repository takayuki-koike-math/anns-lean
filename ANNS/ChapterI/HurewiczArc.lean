module

public import ANNS.ChapterI.HurewiczTree
public import ANNS.ChapterI.HurewiczSquare

/-! # Edges of singular simplices and abelianized triangle identities
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function CategoryTheory Convexity unitInterval
open scoped Simplicial
universe u v

namespace ANNS.AlgebraicTopology.Hurewicz

variable {X : Type u} [TopologicalSpace X] {x y z : X}

def atTime (s : S X 1) (t : I) : X := TopCat.toSSetObj₁Equiv s (.up t)

def arc (s : S X 1) : Path (atTime s 0) (atTime s 1) where
  toFun := atTime s
  continuous_toFun := (TopCat.toSSetObj₁Equiv s).hom.continuous.comp continuous_uliftUp
  source' := rfl
  target' := rfl

theorem pathSimplex_arc (s : S X 1) : pathSimplex (arc s) = s := by
  apply TopCat.toSSetObj₁Equiv.injective
  rw [pathSimplex,Equiv.apply_symm_apply]
  rfl

theorem arc_pathSimplex (p : Path x y) (t : I) : arc (pathSimplex p) t = p t := by
  change TopCat.toSSetObj₁Equiv (pathSimplex p) (.up t) = _
  rw [pathSimplex,Equiv.apply_symm_apply]
  rfl

open Triangle
def triangleMap (s : S X 2) : C(Simplex,X) := TopCat.toSSetObjEquiv _ _ s

theorem at_face (s : S X 2) (i : Fin 3) (t : I) :
    arc ((simplices X).δ i s) t =
      triangleMap s (StdSimplex.map i.succAbove (StdSimplex.homeomorphI.symm t)) := rfl

variable [PathConnectedSpace X] (o : X)

def weight (s : S X 1) : Ab o := label o (arc s)

theorem weight_path (p : Path x y) : weight o (pathSimplex p) = label o p :=
  label_eq o _ p (arc_pathSimplex p)

theorem weight_triangle (s : S X 2) :
    weight o ((simplices X).δ 0 s) - weight o ((simplices X).δ 1 s) +
      weight o ((simplices X).δ 2 s) = 0 := by
  let F := squash (triangleMap s)
  have he := label_homotopic o (square_rel F)
  rw [label_trans,label_trans] at he
  have hN : label o (north.map F.continuous) = 0 :=
    (label_eq o _ (Path.refl (F (0,1))) (north_const (triangleMap s))).trans (label_refl o _)
  have hE : weight o ((simplices X).δ 0 s) = label o (east.map F.continuous) := by
    apply label_eq
    intro t
    rw [at_face,Triangle.face_zero,Homeomorph.apply_symm_apply]
    rfl
  have hW : weight o ((simplices X).δ 1 s) = label o (west.map F.continuous) := by
    apply label_eq
    intro t
    rw [at_face,Triangle.face_one,Homeomorph.apply_symm_apply]
    rfl
  have hB : weight o ((simplices X).δ 2 s) = label o (bottom.map F.continuous) := by
    apply label_eq
    intro t
    rw [at_face,Triangle.face_two,Homeomorph.apply_symm_apply]
    rfl
  rw [hN,add_zero] at he
  rw [hE,hW,hB,← he]
  abel

end ANNS.AlgebraicTopology.Hurewicz
