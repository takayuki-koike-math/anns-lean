module

public import ANNS.ChapterIII.SamuelHeadApprox

/-! # ANNS III.2.71–72. Change of coefficients and dilation of derivative arrays -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1140000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel

open Set IsLocalRing
open scoped Classical nonZeroDivisors
open SurfaceDescent.Curve
variable {A B : Type} [CommRing A] [CommRing B] {D P Q I : Ideal A}
    {a x y : A} {ι σ : Type} {m n k d r : ℕ}
variable {α : ℂ →+* A} {β : ℂ →+* B} {f : A →+* B}
variable {s t u v : Multiset ι} {i j : ι}

variable {J : Ideal B} {b c ε : B} {g g₁ g₂ : Multiset ι → B} {t₀ : Multiset ι → A}
variable {L M N : Submodule B (Multiset ι → B)}
variable {G : σ → Multiset ι → B} {C C₁ : σ → Multiset ι → Prop} {p : σ → Multiset ι}
variable {F : Submodule A (Multiset ι → A)}

/-- Change coefficients and multiply each derivative by a power of the
equation of the exceptional divisor. -/
def dilation (f : A →+* B) (ε : B) : (Multiset ι → A) →ₛₗ[f] (Multiset ι → B) where
  toFun x s := ε^s.card * f (x s)
  map_add' x y := by
    funext s
    rw [Pi.add_apply,map_add,mul_add]
    rfl
  map_smul' b x := by
    funext s
    change _ * f (b * x s) = f b * (ε^s.card * f (x s))
    rw [map_mul,mul_left_comm]

theorem dilate_apply (f : A →+* B) (ε : B) (x : Multiset ι → A) (s : Multiset ι) :
    dilation f ε x s = ε^s.card * f (x s) := rfl

theorem dilate_var (f : A →+* B) (ε : B) (i : ι) (x : Multiset ι → A) :
    dilation f ε (pushVar i x) = ε • pushVar i (dilation f ε x) := by
  funext s
  rw [dilate_apply,Pi.smul_apply,smul_eq_mul]
  by_cases h : i ∈ s
  · obtain ⟨s,rfl⟩ := Multiset.exists_cons_of_mem h
    rw [push_cons,push_cons,dilate_apply,map_nsmul,nsmul_eq_mul,nsmul_eq_mul,
      Multiset.card_cons,pow_succ]
    ring
  rw [push_miss h,push_miss h,map_zero,mul_zero,mul_zero]

theorem dilate_push (f : A →+* B) (ε : B) (t : Multiset ι) (x : Multiset ι → A) :
    dilation f ε (push t x) = ε^t.card • push t (dilation f ε x) := by
  induction t using Multiset.induction_on with
  | empty => rw [push_zero,push_zero,Multiset.card_zero,pow_zero,one_smul]
  | cons i t ih =>
    rw [push_step,dilate_var,ih,map_smul,push_step,Multiset.card_cons,pow_succ',mul_smul]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
