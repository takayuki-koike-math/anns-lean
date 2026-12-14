module

public import ANNS.ChapterI.NullHomotopicLoopBoundary
public import ANNS.ChapterI.SingularHomology
public import ANNS.ChapterI.SimplicialChainGenerators
public import ANNS.ChapterI.ChainCohomology
public import Mathlib.GroupTheory.Abelianization.Defs

/-! # ANNS I.7.12 — the triangle for concatenation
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

open Triangle

def clock : C(I × I,I) where
  toFun u := ⟨(1 - (u.2:ℝ)) * (u.1:ℝ) / 2 + u.2, by
    have ha := u.1.property
    have hb := u.2.property
    constructor <;> nlinarith [ha.1,ha.2,hb.1,hb.2]⟩
  continuous_toFun := by fun_prop

def time : C(Simplex,I) :=
  descend clock 1 (by intro s; ext; simp [clock])

theorem time_eq (s t : I) :
    (time (squareToTriangle (s,t)):ℝ) = (1 - (t:ℝ)) * (s:ℝ) / 2 + t := by
  unfold time
  rw [descend_square]
  rfl

variable (p : Path x y) (q : Path y z)

def join : (TopCat.toSSet.obj (TopCat.of X)) _⦋2⦌ :=
  (TopCat.toSSetObjEquiv _ _).symm
    ⟨fun s ↦ p.trans q (time s), (p.trans q).continuous.comp time.continuous⟩

theorem join_left (s : I) :
    p.trans q (time (squareToTriangle (s,0))) = p s := by
  rw [Path.trans_apply,dite_eq_left (by rw [time_eq]; simp; linarith [s.property.2])]
  congr 1
  ext
  simp [time_eq]
  ring

theorem join_right (s : I) :
    p.trans q (time (squareToTriangle (1,s))) = q s := by
  rw [Path.trans_apply]
  split
  next h =>
    rw [time_eq] at h
    simp at h
    have hs : s = 0 := Subtype.ext (by change (s:ℝ) = 0; linarith [s.property.1])
    trans y
    · convert p.target using 2
      ext
      simp [time_eq,hs]
    · rw [hs,q.source]
  next =>
    congr 1
    ext
    simp [time_eq]
    ring

theorem face0 :
    (TopCat.toSSet.obj (TopCat.of X)).δ 0 (join p q) = pathSimplex (q) := by
  apply (TopCat.toSSetObjEquiv _ _).injective
  ext s
  change p.trans q (time (StdSimplex.map (0 : Fin 3).succAbove s)) =
    (q) (StdSimplex.homeomorphI s)
  rw [Triangle.face_zero]
  exact join_right p q _

theorem face1 :
    (TopCat.toSSet.obj (TopCat.of X)).δ 1 (join p q) = pathSimplex (p.trans q) := by
  apply (TopCat.toSSetObjEquiv _ _).injective
  ext s
  change p.trans q (time (StdSimplex.map (1 : Fin 3).succAbove s)) =
    (p.trans q) (StdSimplex.homeomorphI s)
  rw [Triangle.face_one]
  congr 1
  ext
  simp [time_eq]

theorem face2 :
    (TopCat.toSSet.obj (TopCat.of X)).δ 2 (join p q) = pathSimplex (p) := by
  apply (TopCat.toSSetObjEquiv _ _).injective
  ext s
  change p.trans q (time (StdSimplex.map (2 : Fin 3).succAbove s)) =
    (p) (StdSimplex.homeomorphI s)
  rw [Triangle.face_two]
  exact join_left p q _

end ANNS.AlgebraicTopology.Hurewicz
