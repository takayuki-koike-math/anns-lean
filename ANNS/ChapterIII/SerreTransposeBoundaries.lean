module

public import ANNS.ChapterIII.SerreReversal

/-! # ANNS III.2.132. Passing the signed comparison to the quotient by the actual transpose range -/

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

namespace Reversal
variable {D E i j n} (A : Reversal D E n) (e : i+j = n)

theorem map_boundaries :
    (transposeToCycles D h j).range.map (A.onCycles h e).toLinearMap = boundaries E s i := by
  ext z
  cases i with
  | zero =>
    have hj : j = n := (Nat.zero_add j).symm.trans e
    have above : Subsingleton (F (j+1)) := hj.symm ▸ A.above_test
    constructor
    · rintro ⟨_,⟨T,rfl⟩,rfl⟩
      have ht : T = 0 := by
        apply ContinuousLinearMap.ext
        intro x
        exact (congrArg T (above.elim x 0)).trans (map_zero T)
      rw [ht,map_zero,map_zero]
      exact Submodule.zero_mem _
    intro hz
    rw [show z = 0 from hz]
    exact Submodule.zero_mem _
  | succ i =>
    have e' : i+(j+1) = n := by omega
    obtain ⟨c,hc,he⟩ := A.differential i j e'
    constructor
    · rintro ⟨_,⟨T,rfl⟩,rfl⟩
      refine ⟨c⁻¹ • A.equiv i (j+1) e' T,Subtype.ext ?_⟩
      change E i (c⁻¹ • A.equiv i (j+1) e' T) = A.equiv (i+1) j e (T.comp (D j))
      rw [map_smul,he,inv_smul_smul₀ hc]
    rintro ⟨y,rfl⟩
    obtain ⟨T,rfl⟩ := (A.equiv i (j+1) e').surjective y
    refine ⟨transposeToCycles D h j (c • T),⟨c • T,rfl⟩,Subtype.ext ?_⟩
    change A.equiv (i+1) j e ((c • T).comp (D j)) = E i (A.equiv i (j+1) e' T)
    rw [he,show (c • T).comp (D j) = c • T.comp (D j) from rfl,map_smul]

def onCohomology : DualGroup D h j ≃ₗ[ℂ] Cohomology E s i :=
  Submodule.Quotient.equiv _ _ (A.onCycles h e) (A.map_boundaries h s e)

theorem onCohomology_mk (T : closedDual D h j) :
    A.onCohomology h s e (Submodule.Quotient.mk T) =
      classOf E s i (A.onCycles h e T) := rfl

end Reversal

end ANNS.ChapterIII.SupportDuality


