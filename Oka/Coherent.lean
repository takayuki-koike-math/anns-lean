module

public import Mathlib.CategoryTheory.Sites.ConcreteSheafification
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Topology.Sheaves.Module
public import Mathlib.Topology.Sheaves.LocallySurjective
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Generators
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent

@[expose] public section
/-! Coherence of a sheaf of modules, with relations tested on every open subset. -/

open Set TopologicalSpace CategoryTheory Limits
namespace Oka.AnalyticSheaf
noncomputable section

variable {Y : Type} [TopologicalSpace Y]
variable (R : TopCat.Sheaf RingCat (TopCat.of Y))

/-- The textbook finite-type and finite-relations definition of a coherent
module sheaf. Relations are checked for every finite tuple on every open set. -/
def Coherent (M : SheafOfModules.{0} R) : Prop :=
  M.IsFiniteType ∧ ∀ (U : Opens Y) (n : ℕ)
    (φ : SheafOfModules.free (Fin n) (R := R.over U) ⟶ M.over U),
    (kernel φ).IsFiniteType

end
end Oka.AnalyticSheaf
