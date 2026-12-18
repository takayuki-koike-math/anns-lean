module

public import Oka.CohomologyPullClosed

/-! Uniqueness of the cohomological pullback from its effect on sections and on the effacing short exact sequences. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.CohomologyPull
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Cartan ClosedSupport CategoryTheory.Abelian
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable (i : TopCat.of X ⟶ TopCat.of Y) {F G : AbSheaf Y}
variable {C C' : ShortComplex (AbSheaf Y)} (h : C.ShortExact)
variable (q : ℕ)

set_option synthInstance.maxHeartbeats 170000
attribute [local instance] CompactTrace.left CompactTrace.right additive

theorem unique (r : ∀ (E : AbSheaf Y) (n : ℕ), E.H n →+ ((inverseImage i).obj E).H n)
    (z : ∀ (E : AbSheaf Y) (x : E.H 0), sections _ (r E 0 x) = onSections i E (sections E x))
    (s : ∀ (E : AbSheaf Y) (n : ℕ) (x : (step E).X₃.H n),
      r E (n+1) (Sheaf.H.δ (step_exact E) n (n+1) rfl x) =
        Sheaf.H.δ (CohomologyPull.exact i (step_exact E)) n (n+1) rfl
          (r (step E).X₃ n x)) (F : AbSheaf Y) (q : ℕ) : r F q = pull i F q := by
  induction q generalizing F with
  | zero =>
    ext x
    exact (sections _).injective ((z F x).trans (zero i x).symm)
  | succ q ih =>
    ext x
    obtain ⟨x,rfl⟩ := step_delta F q x
    rw [s,ih,delta i (step_exact F) q x]
end Oka.Grauert.CohomologyPull
