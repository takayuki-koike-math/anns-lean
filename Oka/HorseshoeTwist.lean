module

public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.Algebra.Homology.HomologySequence

/-! The off-diagonal differential in a degreewise split resolution of a short exact sequence. -/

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

abbrev diff {W : C} (L : InjectiveResolution W) (n : ℕ) :=
  L.cocomplex.d n (n+1)

abbrev aug {W : C} (L : InjectiveResolution W) : W ⟶ L.cocomplex.X 0 := L.ι.f 0

@[reassoc (attr := simp)] theorem aug_diff : aug I ≫ diff I 0 = 0 :=
  I.ι_f_zero_comp_complex_d

@[reassoc (attr := simp)] theorem diff_sq (n : ℕ) : diff I n ≫ diff I (n+1) = 0 :=
  I.cocomplex.d_comp_d _ _ _

abbrev Entry (n : ℕ) := J.cocomplex.X n ⟶ I.cocomplex.X (n+1)

def Step (n : ℕ) (u : Entry I J n) (v : Entry I J (n+1)) :=
  diff J n ≫ v = -(u ≫ diff I (n+1))

abbrev Pair (n : ℕ) := Σ' (u : Entry I J n) (v : Entry I J (n+1)), Step I J n u v

def next (n : ℕ) (t : Pair I J n) : Pair I J (n+1) := by
  obtain ⟨a,b,h⟩ := t
  unfold Step at h
  have hz : diff J n ≫ (-(b ≫ diff I (n+2))) = 0 := by
    rw [Preadditive.comp_neg,← assoc,h,Preadditive.neg_comp,assoc,diff_sq,comp_zero,neg_zero,neg_zero]
  exact ⟨b,(J.exact_succ n).descToInjective _ hz,(J.exact_succ n).comp_descToInjective _ hz⟩

def pairs (t : Pair I J 0) : (n : ℕ) → Pair I J n
  | 0 => t
  | n+1 => next I J n (pairs t n)

theorem steps (t : Pair I J 0) (n : ℕ) :
    Step I J n (pairs I J t n).1 (pairs I J t (n+1)).1 := by
  rw [pairs]
  generalize pairs I J t n = r
  cases r with
  | mk x h => cases h with
    | mk y hy => exact hy

structure Twist (S : ShortComplex C) (I : InjectiveResolution S.X₁)
    (J : InjectiveResolution S.X₃) where
  a : S.X₂ ⟶ I.cocomplex.X 0
  t (n : ℕ) : Entry I J n
  left : S.f ≫ a = aug I
  bottom : S.g ≫ aug J ≫ t 0 = -(a ≫ diff I 0)
  square (n : ℕ) : Step I J n (t n) (t (n+1))

theorem twist (h : S.ShortExact) (I : InjectiveResolution S.X₁)
    (J : InjectiveResolution S.X₃) : Nonempty (Twist S I J) := by
  have hm := h.mono_f
  have he := h.epi_g
  let a := Injective.factorThru (aug I) S.f
  have ha : S.f ≫ a = aug I := Injective.comp_factorThru _ _
  have h0 : S.f ≫ (-(a ≫ diff I 0)) = 0 := by
    rw [Preadditive.comp_neg,← assoc,ha,aug_diff,neg_zero]
  let b := h.exact.descToInjective _ h0
  have hb : S.g ≫ b = -(a ≫ diff I 0) := h.exact.comp_descToInjective _ _
  let t := Injective.factorThru b (aug J)
  have ht : S.g ≫ aug J ≫ t = -(a ≫ diff I 0) := by
    rw [show aug J ≫ t = b from Injective.comp_factorThru _ _,hb]
  have hz : aug J ≫ (-(t ≫ diff I 1)) = 0 := by
    apply (cancel_epi S.g).mp
    rw [Preadditive.comp_neg,Preadditive.comp_neg,← assoc,← assoc,assoc S.g (aug J),ht,
      Preadditive.neg_comp,assoc,diff_sq,comp_zero,neg_zero,neg_zero,comp_zero]
  let r : Pair I J 0 :=
    ⟨t,J.exact₀.descToInjective _ hz,J.exact₀.comp_descToInjective _ hz⟩
  exact ⟨a,fun n => (pairs I J r n).1,ha,ht,steps I J r⟩

end Oka.Grauert.Horseshoe
