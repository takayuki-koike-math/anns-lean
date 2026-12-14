module

public import Mathlib.Algebra.Group.Int.TypeTags
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Tactic

/-! # ANNS I.7.21: pointwise multiplication of cochains requires commutativity

Already for homomorphisms from the free abelian group on one generator,
the pointwise product of the two power homomorphisms is a homomorphism
if and only if their values on the generator commute. This is the precise
obstruction in the remark, and does not assert that the set could never
be equipped with some unrelated group structure.
-/

@[expose] public section
noncomputable section
open Function

namespace ANNS.NonabelianCochains

variable {G : Type*} [Group G]

def powers (a : G) : Multiplicative ℤ →* G where
  toFun z := a ^ z.toAdd
  map_one' := by simp
  map_mul' x y := by simp [zpow_add]

theorem pointwise_product_hom_iff (a b : G) :
    (∃ h : Multiplicative ℤ →* G,∀ z,h z=powers a z*powers b z) ↔ Commute a b := by
  constructor
  · rintro ⟨h,hh⟩
    have hm := h.map_mul (Multiplicative.ofAdd (1 : ℤ)) (Multiplicative.ofAdd (1 : ℤ))
    simp only [hh] at hm
    change a^(2 : ℤ)*b^(2 : ℤ)=(a^(1 : ℤ)*b^(1 : ℤ))*(a^(1 : ℤ)*b^(1 : ℤ)) at hm
    simp only [zpow_ofNat,pow_two,pow_one] at hm
    have hc : a*(a*b)*b=a*(b*a)*b := by simpa only [mul_assoc] using hm
    exact mul_left_cancel (mul_right_cancel hc)
  · intro hab
    refine ⟨powers (a*b),fun z ↦ ?_⟩
    exact hab.mul_zpow z.toAdd

/-- Any pair of noncommuting coefficients obstructs the usual cochain group law. -/
theorem pointwise_product_not_hom {a b : G} (hab : ¬ Commute a b) :
    ¬ ∃ h : Multiplicative ℤ →* G,∀ z,h z=powers a z*powers b z :=
  fun h ↦ hab ((pointwise_product_hom_iff a b).mp h)

/-- A concrete coefficient group: two transpositions in S_3. -/
theorem symmetric_group_counterexample :
    ¬ ∃ h : Multiplicative ℤ →* Equiv.Perm (Fin 3),∀ z,
      h z=powers (Equiv.swap 0 1) z*powers (Equiv.swap 1 2) z := by
  apply pointwise_product_not_hom
  intro hc
  have he := congrArg (fun p : Equiv.Perm (Fin 3) ↦ p 0) hc.eq
  norm_num [Equiv.Perm.mul_apply, Equiv.swap_apply_def] at he

end ANNS.NonabelianCochains
