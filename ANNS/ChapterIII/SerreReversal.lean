module

public import ANNS.ChapterIII.SerreSignedComparison

/-! # ANNS III.2.132. Comparison of reversed complexes of continuous duals, including degree zero -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.SupportDuality

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 6000
open ANNS.NonnegativeCohomology DolbeaultQuotient Topology Function Set
variable {F : ℕ → Type} [∀ n, AddCommGroup (F n)] [∀ n, Module ℂ (F n)]
    [∀ n, TopologicalSpace (F n)]
    (D : ∀ n, F n →L[ℂ] F (n+1)) (h : ∀ n, (D (n+1)).comp (D n) = 0)
    (j : ℕ)
variable {G : ℕ → Type} [∀ i, AddCommGroup (G i)] [∀ i, Module ℂ (G i)]
    (E : ∀ i, G i →ₗ[ℂ] G (i+1)) (s : ∀ i y, E (i+1) (E i y) = 0)
    (i : ℕ) (n : ℕ)

theorem closedDual_zero (T : StrongDual ℂ (F 0)) : T ∈ closedDual D h 0 := by
  intro x hx
  have e : x = 0 := hx
  subst x
  exact map_zero T

theorem closedDual_succ (T : StrongDual ℂ (F (j+1))) :
    T ∈ closedDual D h (j+1) ↔ T.comp (D j) = 0 := by
  constructor
  · intro ht
    apply ContinuousLinearMap.ext
    intro x
    exact ht ⟨D j x,DFunLike.congr_fun (h j) x⟩ ⟨x,rfl⟩
  intro ht
  rintro _ ⟨x,rfl⟩
  exact DFunLike.congr_fun ht x

/-- A genuine comparison at complementary degrees. The scalar accounts for the
sign in the convention for the distributional derivative. -/
structure Reversal where
  equiv : ∀ i j : ℕ, i+j = n → StrongDual ℂ (F j) ≃ₗ[ℂ] G i
  differential : ∀ i j : ℕ, ∀ e : i+(j+1) = n, ∃ c : ℂ, c ≠ 0 ∧
    ∀ T, E i (equiv i (j+1) e T) =
      c • equiv (i+1) j (by rw [Nat.add_assoc,Nat.add_comm 1]; exact e) (T.comp (D j))
  above_test : Subsingleton (F (n+1))
  above_current : Subsingleton (G (n+1))

namespace Reversal
variable {D E i j n} (A : Reversal D E n) (e : i+j = n)

theorem closed_iff (T : StrongDual ℂ (F j)) :
    T ∈ closedDual D h j ↔ E i (A.equiv i j e T) = 0 := by
  cases j with
  | zero =>
    rw [Nat.add_zero] at e
    subst n
    exact iff_of_true (closedDual_zero D h T) (A.above_current.elim _ _)
  | succ j =>
    obtain ⟨c,hc,he⟩ := A.differential i j e
    rw [closedDual_succ,he,smul_eq_zero_iff_right hc,map_eq_zero_iff _ (A.equiv (i+1) j (by omega)).injective]

theorem map_closed :
    (closedDual D h j).map (A.equiv i j e).toLinearMap = cycles E i := by
  ext y
  obtain ⟨T,rfl⟩ := (A.equiv i j e).surjective y
  change (∃ U ∈ closedDual D h j, A.equiv i j e U = A.equiv i j e T) ↔
    E i (A.equiv i j e T) = 0
  simp only [(A.equiv i j e).injective.eq_iff,exists_eq_right]
  exact A.closed_iff h e T

def onCycles : closedDual D h j ≃ₗ[ℂ] cycles E i :=
  (A.equiv i j e).ofSubmodules _ _ (A.map_closed h e)

theorem onCycles_val (T : closedDual D h j) : (A.onCycles h e T).val = A.equiv i j e T.val := rfl

end Reversal

end ANNS.ChapterIII.SupportDuality
