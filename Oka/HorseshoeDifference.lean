module

public import Oka.HorseshoeFilling

/-! The discrepancy of the two twists is null-homotopic, starting with the commutative square of the given short exact sequences. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category
open scoped Classical
namespace Oka.Grauert.Horseshoe
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
universe v u
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {S : ShortComplex C} {A Z : C}
variable {I : InjectiveResolution S.X₁} {J : InjectiveResolution S.X₃}
variable (T : Twist S I J)
variable {S' : ShortComplex C} {I' : InjectiveResolution S'.X₁} {J' : InjectiveResolution S'.X₃}
variable (T' : Twist S' I' J') (a : S ⟶ S')
open InjectiveResolution


def discrepancy (n : ℕ) : Entry I' J n :=
  (desc a.τ₃ J' J).f n ≫ T'.t n - T.t n ≫ (desc a.τ₁ I' I).f (n+1)

theorem discrepancy_step (n : ℕ) :
    Step I' J n (discrepancy T T' a n) (discrepancy T T' a (n+1)) := by
  have h := T.square n
  have k := T'.square n
  unfold Step at *
  rw [discrepancy,discrepancy,Preadditive.comp_sub,← assoc,← assoc,
    ← (desc a.τ₃ J' J).comm,assoc,k,h,Preadditive.comp_neg,Preadditive.neg_comp,
    Preadditive.sub_comp,assoc,assoc,assoc,(desc a.τ₁ I' I).comm,neg_sub_neg,neg_sub]

theorem start_fill (h : S.ShortExact) :
    ∃ w : J.cocomplex.X 0 ⟶ I'.cocomplex.X 0,
      S.g ≫ aug J ≫ w = a.τ₂ ≫ T'.a - T.a ≫ (desc a.τ₁ I' I).f 0 := by
  let r := a.τ₂ ≫ T'.a - T.a ≫ (desc a.τ₁ I' I).f 0
  have hz : S.f ≫ r = 0 := by
    unfold r
    rw [Preadditive.comp_sub,← assoc,← a.comm₁₂,assoc,T'.left,← assoc,T.left]
    exact sub_eq_zero.mpr (desc_commutes_zero _ _ _).symm
  let b := h.exact.descToInjective r hz
  let w := Injective.factorThru b (aug J)
  refine ⟨w,?_⟩
  rw [show aug J ≫ w = b from Injective.comp_factorThru _ _]
  exact h.exact.comp_descToInjective _ _

theorem compatible_start (h : S.ShortExact) {w : J.cocomplex.X 0 ⟶ I'.cocomplex.X 0}
    (hw : S.g ≫ aug J ≫ w = a.τ₂ ≫ T'.a - T.a ≫ (desc a.τ₁ I' I).f 0) :
    aug J ≫ (w ≫ diff I' 0 + discrepancy T T' a 0) = 0 := by
  have := h.epi_g
  rw [← cancel_epi S.g,Preadditive.comp_add,Preadditive.comp_add,← assoc (aug J) w,
    ← assoc S.g _ (diff I' 0),hw,Preadditive.sub_comp,assoc,assoc,
    (desc a.τ₁ I' I).comm,discrepancy,Preadditive.comp_sub,Preadditive.comp_sub,
    ← assoc (aug J),show aug J ≫ _ = _ from desc_commutes_zero a.τ₃ J' J,
    assoc,← assoc S.g a.τ₃,← a.comm₂₃,assoc,T'.bottom,
    ← assoc (aug J) (T.t 0),← assoc S.g (aug J ≫ T.t 0),
    T.bottom,Preadditive.comp_neg,Preadditive.neg_comp,assoc,comp_zero]
  unfold diff
  abel

end Oka.Grauert.Horseshoe
