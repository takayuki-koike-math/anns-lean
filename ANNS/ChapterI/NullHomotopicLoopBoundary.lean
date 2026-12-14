module

public import ANNS.ChapterI.TriangleFaces
public import ANNS.ChapterI.FundamentalGroups
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj

/-! # The explicit bounding simplex in ANNS I.7.12

A null homotopy gives a continuous singular 2-simplex. Its first two
faces are the same constant simplex and its last face is the original
loop. The alternating boundary is therefore exactly that loop, as a
chain, without any subdivision or external homotopy-invariance input.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory Limits Convexity
open scoped Simplicial
universe u v w

namespace ANNS.AlgebraicTopology

variable {X : Type w} [TopologicalSpace X] {x : X}

def pathSimplex {x y : X} (p : Path x y) : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌ :=
  TopCat.toSSetObj₁Equiv.symm ((TopCat.pathEquiv (X := TopCat.of X)).symm p).hom

def constantOneSimplex (x : X) : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌ :=
  (TopCat.toSSetObjEquiv _ _).symm (ContinuousMap.const _ x)

/-- The original fundamental-group hypothesis is exactly a relative null homotopy. -/
theorem loopClass_eq_one_iff {p : Path x x} :
    loopClass p = 1 ↔ p.Homotopic (Path.refl x) := by
  constructor
  · intro hp
    have he : Path.Homotopic.Quotient.mk p = Path.Homotopic.Quotient.mk (Path.refl x) :=
      congrArg (fun q : Pi1 X x ↦ FundamentalGroup.toPath (MulOpposite.unop q)) hp
    exact Quotient.exact he
  · intro hp
    exact congrArg (fun q : Path.Homotopic.Quotient x x ↦
      MulOpposite.op (FundamentalGroup.fromPath q)) (Quotient.sound hp)

/-- The filling simplex constructed from an actual relative-endpoint homotopy. -/
def nullBoundingSimplex {p : Path x x} (H : p.Homotopy (Path.refl x)) :
    (TopCat.toSSet.obj (TopCat.of X)) _⦋2⦌ :=
  (TopCat.toSSetObjEquiv _ _).symm (Triangle.nullHomotopyTriangle H)

theorem nullBoundingSimplex_face_zero {p : Path x x} (H : p.Homotopy (Path.refl x)) :
    (TopCat.toSSet.obj (TopCat.of X)).δ 0 (nullBoundingSimplex H) = constantOneSimplex x := by
  apply (TopCat.toSSetObjEquiv _ _).injective
  ext z
  change Triangle.nullHomotopyTriangle H (StdSimplex.map (0 : Fin 3).succAbove z) = x
  exact Triangle.nullHomotopyTriangle_face_zero H z

theorem nullBoundingSimplex_face_one {p : Path x x} (H : p.Homotopy (Path.refl x)) :
    (TopCat.toSSet.obj (TopCat.of X)).δ 1 (nullBoundingSimplex H) = constantOneSimplex x := by
  apply (TopCat.toSSetObjEquiv _ _).injective
  ext z
  change Triangle.nullHomotopyTriangle H (StdSimplex.map (1 : Fin 3).succAbove z) = x
  exact Triangle.nullHomotopyTriangle_face_one H z

theorem nullBoundingSimplex_face_two {p : Path x x} (H : p.Homotopy (Path.refl x)) :
    (TopCat.toSSet.obj (TopCat.of X)).δ 2 (nullBoundingSimplex H) = pathSimplex p := by
  apply (TopCat.toSSetObjEquiv _ _).injective
  ext z
  change Triangle.nullHomotopyTriangle H (StdSimplex.map (2 : Fin 3).succAbove z) =
    p (StdSimplex.homeomorphI z)
  exact Triangle.nullHomotopyTriangle_face_two H z

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C] (R : C)

/-- I.7.12: the explicit singular two-simplex has boundary equal to the loop. -/
theorem nullBoundingSimplex_boundary {p : Path x x} (H : p.Homotopy (Path.refl x)) :
    (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (nullBoundingSimplex H) ≫
      ((TopCat.toSSet.obj (TopCat.of X)).chainComplex R).d 2 1 = pathChain R p := by
  rw [SSet.ιChainComplex_d, Fin.sum_univ_three,
    nullBoundingSimplex_face_zero, nullBoundingSimplex_face_one, nullBoundingSimplex_face_two]
  simp [pathChain, pathSimplex]

/-- A null-homotopic loop is a boundary in the actual singular chain complex. -/
theorem loop_boundary_of_nullhomotopic {p : Path x x} (hp : p.Homotopic (Path.refl x)) :
    ∃ σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋2⦌,
      (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex σ ≫
        ((TopCat.toSSet.obj (TopCat.of X)).chainComplex R).d 2 1 = pathChain R p := by
  obtain ⟨H⟩ := hp
  exact ⟨nullBoundingSimplex H, nullBoundingSimplex_boundary R H⟩

/-- I.7.12 with the source's literal hypothesis [γ]=1 in π₁(X,x). -/
theorem loop_boundary_of_class_eq_one {p : Path x x} (hp : loopClass p = 1) :
    ∃ σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋2⦌,
      (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex σ ≫
        ((TopCat.toSSet.obj (TopCat.of X)).chainComplex R).d 2 1 = pathChain R p :=
  loop_boundary_of_nullhomotopic R (loopClass_eq_one_iff.mp hp)

end ANNS.AlgebraicTopology
