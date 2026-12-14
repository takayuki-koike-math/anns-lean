module

public import ANNS.ChapterI.CechComplexCoefficients
public import ANNS.ChapterI.NonnegativeCohomologyEquiv

/-! # Identical intersection nerves give identical actual Cech complexes

The map keeps every tuple of indices, including repetitions, and changes
only its proof of nonemptiness. The alternating differential commutes.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open scoped BigOperators

namespace ANNS.CechComplexCoefficients

variable {X Y κ : Type*} (U : κ → Set X) (V : κ → Set Y)
    (h : ∀ q (t : Fin (q+1) → κ),(∃ x,∀ i,x ∈ U (t i)) ↔ ∃ y,∀ i,y ∈ V (t i))

def tupleEquiv (q : ℕ) : CechCochains.Tuple U q ≃ CechCochains.Tuple V q where
  toFun t := ⟨t.val,(h q t.val).mp t.property⟩
  invFun t := ⟨t.val,(h q t.val).mpr t.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable (F : Type*) [AddCommGroup F] [Module ℂ F]

def nerveCochainEquiv (q : ℕ) : CechCochains.Cochain U F q ≃ₗ[ℂ] CechCochains.Cochain V F q where
  toFun c t := c ((tupleEquiv U V h q).symm t)
  invFun c t := c (tupleEquiv U V h q t)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem nerveCochainEquiv_d (q : ℕ) (c : CechCochains.Cochain U F q) :
    nerveCochainEquiv U V h F (q+1) (differential U F q c)=
      differential V F q (nerveCochainEquiv U V h F q c) := by
  funext t
  change differential U F q c ((tupleEquiv U V h (q+1)).symm t)=_
  rw [differential_apply,differential_apply]
  apply Finset.sum_congr rfl
  intro i _
  rfl

def nerveCohomologyEquiv (q : ℕ) : Cohomology U F q ≃ₗ[ℂ] Cohomology V F q :=
  NonnegativeCohomology.cohomologyEquiv (differential U F) (differential_square U F)
    (differential V F) (differential_square V F)
    (nerveCochainEquiv U V h F) (nerveCochainEquiv_d U V h F) q

end ANNS.CechComplexCoefficients
