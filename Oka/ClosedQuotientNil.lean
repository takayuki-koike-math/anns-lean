module

public import Oka.ClosedQuotientKernel

/-! Powers of the ambient vanishing ideal bound all mixed products in the reduction kernel. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ClosedQuotient
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing Restriction
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (F : ∀ y : Y, Ideal (stalk S y))
variable {U V W : Opens Y} {y : Y} {E : Set Y}
variable {P Q L : Opens E} {p : E} {I J : Type}
variable (l : ∀ p : E, F p.val ≤ maximal D p.val)

theorem kills_of_products {n : ℕ} (a : Coeff (sheaf D F E) P)
    (k : ∀ (x : P) (t : stalk S x.val.val), t ∈ (Components.along D E x.val.val) ^ n →
      eval D F x a * mk D F x.val.val t = 0) :
    Kills (reduction D F l) n a := by
  induction n generalizing P with
  | zero =>
    change a = 0
    apply ext D F
    intro x
    let _ := StalkRing.ring D x.val.val
    have t := k x 1 (by rw [pow_zero,Ideal.one_eq_top]; trivial)
    rw [map_one,mul_one] at t
    rw [map_zero,t]
  | succ n ih =>
    intro Q i b hb
    apply ih
    intro x t ht
    let _ := StalkRing.ring D x.val.val
    obtain ⟨s,hs,e⟩ := eval_kernel D F l b x hb
    rw [map_mul,eval_res,← e,mul_assoc,← map_mul]
    apply k ⟨x.val,i x.property⟩
    rw [pow_succ']
    exact Ideal.mul_mem_mul hs ht

theorem nil_on (n : ℕ) (k : ∀ x : P, (Components.along D E x.val.val) ^ n ≤ F x.val.val) :
    Kills (reduction D F l) n (1 : Coeff (sheaf D F E) P) := by
  apply kills_of_products
  intro x t ht
  rw [map_one,one_mul,mk_eq_zero]
  exact k x ht
end Oka.Grauert.ClosedQuotient
