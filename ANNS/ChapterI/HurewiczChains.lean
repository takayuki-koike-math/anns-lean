module

public import ANNS.ChapterI.HurewiczSplit

/-! # ANNS I.7.12 — path classes modulo singular boundaries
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

open SimplicialChains
abbrev simplices (X : Type u) [TopologicalSpace X] := TopCat.toSSet.obj (TopCat.of X)
abbrev S (X : Type u) [TopologicalSpace X] (n : ℕ) := (simplices X) _⦋n⦌
abbrev K (X : Type u) [TopologicalSpace X] := SimplicialCochains.integerComplex (simplices X)
abbrev Cn (X : Type u) [TopologicalSpace X] (n : ℕ) := (K X).X n
abbrev d (X : Type u) [TopologicalSpace X] (n : ℕ) := ((K X).d (n+1) n).hom
abbrev Reduced (X : Type u) [TopologicalSpace X] := Cn X 1 ⧸ (d X 1).range
scoped instance reducedModule (X : Type u) [TopologicalSpace X] : Module ℤ (Reduced X) :=
  Submodule.Quotient.module (d X 1).range

def reduce (X : Type u) [TopologicalSpace X] : Cn X 1 →ₗ[ℤ] Reduced X := (d X 1).range.mkQ

def chain (p : Path x y) : Cn X 1 := generator (simplices X) (pathSimplex p)
def vertex (x : X) : Cn X 0 := generator (simplices X) (TopCat.toSSetObj₀Equiv.symm x)

theorem chain_boundary (p : Path x y) : d X 0 (chain p) = vertex y - vertex x := by
  exact congrArg (fun c : ModuleCat.of ℤ (ULift.{u} ℤ) ⟶ Cn X 0 ↦ c.hom (.up 1))
    (pathChain_boundary _ p)

theorem triangle_boundary (s : S X 2) :
    d X 1 (generator (simplices X) s) =
      generator (simplices X) ((simplices X).δ 0 s) -
      generator (simplices X) ((simplices X).δ 1 s) +
      generator (simplices X) ((simplices X).δ 2 s) := by
  simpa [Fin.sum_univ_three, sub_eq_add_neg] using boundary_generator (simplices X) 1 s

theorem reduce_d (c : Cn X 2) : reduce X (d X 1 c) = 0 :=
  (Submodule.Quotient.mk_eq_zero (d X 1).range).mpr ⟨c,rfl⟩

def edge (p : Path x y) : Reduced X := reduce X (chain p)

theorem edge_trans (p : Path x y) (q : Path y z) :
    edge (p.trans q) = edge p + edge q := by
  have h := reduce_d (generator (simplices X) (join p q))
  rw [triangle_boundary,face0,face1,face2,map_add,map_sub] at h
  change edge q - edge (p.trans q) + edge p = 0 at h
  exact sub_eq_zero.mp (by rw [← neg_eq_zero]; convert h using 1; abel)

theorem edge_null {p : Path x x} (hp : p.Homotopic (Path.refl x)) : edge p = 0 := by
  obtain ⟨s,he⟩ := loop_boundary_of_nullhomotopic (ModuleCat.of ℤ (ULift.{u} ℤ)) hp
  have h : d X 1 (generator (simplices X) s) = chain p :=
    congrArg (fun c : ModuleCat.of ℤ (ULift.{u} ℤ) ⟶ Cn X 1 ↦ c.hom (.up 1)) he
  rw [edge,← h,reduce_d]

theorem edge_symm (p : Path x y) : edge p.symm = -edge p := by
  exact eq_neg_of_add_eq_zero_right ((edge_trans p p.symm).symm.trans
    (edge_null (Path.Homotopic.trans_symm p)))

theorem edge_homotopic {p q : Path x y} (h : p.Homotopic q) : edge p = edge q := by
  have e := edge_null ((h.hcomp (Path.Homotopic.refl _)).trans (Path.Homotopic.trans_symm q))
  rw [edge_trans,edge_symm,← sub_eq_add_neg] at e
  exact sub_eq_zero.mp e

end ANNS.AlgebraicTopology.Hurewicz
