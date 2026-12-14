module

public import ANNS.ChapterII.AdjunctionUniversal
public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
public import Mathlib.LinearAlgebra.Basis.Defs

/-! # ANNS II.3.17: free modules, their actual adjunction and the basis isomorphism -/

@[expose] public section
noncomputable section

open CategoryTheory
open scoped BigOperators

namespace ANNS.ChapterII

universe u

variable (R : Type u) [Ring R]

/-- II.3.17, including the stated generalization from complex vector spaces to
modules over any ring. The free object is the actual finitely supported module. -/
def example_3_17 : ModuleCat.free R ⊣ forget (ModuleCat.{u} R) := ModuleCat.adj R

theorem example_3_17_homEquiv {S : Type u} {V : ModuleCat.{u} R}
    (f : (ModuleCat.free R).obj S ⟶ V) (s : S) :
    (example_3_17 R).homEquiv S V f s = f (ModuleCat.freeMk s) := by
  rw [example_3_17, ModuleCat.adj_homEquiv]
  rfl

theorem example_3_17_map_basis {S T : Type u} (a : S ⟶ T) (s : S) :
    (ModuleCat.free R).map a (ModuleCat.freeMk s) = ModuleCat.freeMk (a s) :=
  ModuleCat.free_map_apply a s

/-- The finite linear-combination formula displayed in the source. -/
theorem example_3_17_map_sum {S T : Type u} (a : S ⟶ T)
    (t : Finset S) (c : S → R) :
    (ModuleCat.free R).map a (∑ s ∈ t, c s • ModuleCat.freeMk s) =
      ∑ s ∈ t, c s • ModuleCat.freeMk (a s) := by
  simp

theorem example_3_17_universal (S : Type u) :
    UniversalFrom (forget (ModuleCat.{u} R)) S ((ModuleCat.free R).obj S)
      ((example_3_17 R).unit.app S) := adjunction_universalFrom (example_3_17 R) S

variable {R} {S : Type u} {V : Type u} [AddCommGroup V] [Module R V]

/-- The canonical free-module description given a basis, using its original
coordinate equivalence rather than a dimension-selected isomorphism. -/
def example_3_17_basis (b : Module.Basis S R V) : (S →₀ R) ≃ₗ[R] V := b.repr.symm

theorem example_3_17_basis_apply (b : Module.Basis S R V) (s : S) :
    example_3_17_basis b (Finsupp.single s 1) = b s := by
  simp [example_3_17_basis]

theorem example_3_17_basis_unique (b : Module.Basis S R V) (e : (S →₀ R) ≃ₗ[R] V)
    (he : ∀ s, e (Finsupp.single s 1) = b s) : e = example_3_17_basis b := by
  apply LinearEquiv.toLinearMap_injective
  apply Finsupp.lhom_ext'
  intro s
  apply LinearMap.ext_ring
  exact (he s).trans (example_3_17_basis_apply b s).symm

end ANNS.ChapterII
