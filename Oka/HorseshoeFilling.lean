module

public import Oka.HorseshoeTwist

/-! Extending the off-diagonal entry of a comparison of split resolutions through all degrees. -/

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


variable (I : InjectiveResolution A) (J : InjectiveResolution Z)
variable (e : ∀ n, Entry I J n)

abbrev Fill (n : ℕ) :=
  Σ' (u : J.cocomplex.X n ⟶ I.cocomplex.X n)
    (v : J.cocomplex.X (n+1) ⟶ I.cocomplex.X (n+1)),
    diff J n ≫ v = u ≫ diff I n + e n

variable (H : ∀ n, Step I J n (e n) (e (n+1)))

def fillNext (n : ℕ) (r : Fill I J e n) : Fill I J e (n+1) := by
  obtain ⟨u,v,h⟩ := r
  have h0 : diff J n ≫ (v ≫ diff I (n+1) + e (n+1)) = 0 := by
    have hn := H n
    unfold Step at hn
    rw [Preadditive.comp_add,← assoc,h,Preadditive.add_comp,assoc,diff_sq,comp_zero,
      zero_add,hn,add_neg_cancel]
  exact ⟨v,(J.exact_succ n).descToInjective _ h0,(J.exact_succ n).comp_descToInjective _ h0⟩

def fillPairs (r : Fill I J e 0) : (n : ℕ) → Fill I J e n
  | 0 => r
  | n+1 => fillNext I J e H n (fillPairs r n)

include H in
theorem fill (u : J.cocomplex.X 0 ⟶ I.cocomplex.X 0)
    (hu : aug J ≫ (u ≫ diff I 0 + e 0) = 0) :
    ∃ w : ∀ n, J.cocomplex.X n ⟶ I.cocomplex.X n,
      w 0 = u ∧ ∀ n, diff J n ≫ w (n+1) = w n ≫ diff I n + e n := by
  let r : Fill I J e 0 :=
    ⟨u,J.exact₀.descToInjective _ hu,J.exact₀.comp_descToInjective _ hu⟩
  refine ⟨fun n => (fillPairs I J e H r n).1,rfl,fun n => ?_⟩
  change diff J n ≫ (fillNext I J e H n (fillPairs I J e H r n)).1 =
    (fillPairs I J e H r n).1 ≫ diff I n + e n
  generalize fillPairs I J e H r n = t
  cases t with
  | mk x h => cases h with
    | mk y hy => exact hy

end Oka.Grauert.Horseshoe
