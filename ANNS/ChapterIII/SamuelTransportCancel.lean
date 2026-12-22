module

public import ANNS.ChapterIII.SamuelTransportModule

/-! # ANNS III.2.71–72. Cancellation modulo the reduced strict transform -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2280000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel

open Set IsLocalRing
open scoped Classical nonZeroDivisors
open SurfaceDescent.Curve
variable {A B : Type} [CommRing A] [CommRing B] {D P Q I : Ideal A}
    {a x y : A} {ι σ : Type} {m n k d r : ℕ}
variable {α : ℂ →+* A} {β : ℂ →+* B} {f : A →+* B}
variable {s t u v : Multiset ι} {i j : ι}

variable {J : Ideal B} {b c ε : B} {g g₁ g₂ : Multiset ι → B}
variable {w : Transport β ι}

/-- Regularity in the reduced quotient by the strict transform. -/
def Cancels (J : Ideal B) (ε : B) : Prop :=
  ∀ b, ε * b ∈ J → b ∈ J

theorem Cancels.mul (h : Cancels J b) (e : Cancels J c) : Cancels J (b*c) :=
  fun t ht => e t (h _ (by rwa [← mul_assoc]))

theorem Cancels.pow (h : Cancels J b) (k : ℕ) : Cancels J (b^k) := by
  induction k with
  | zero => exact fun t ht => by simpa using ht
  | succ k ih => rw [pow_succ]; exact ih.mul h

namespace Transport

theorem through.cancel (r : Cancels J ε) (e : w.through J k (ε • g)) :
    w.through J k g := by
  induction k generalizing g with
  | zero => exact r _ e
  | succ k ih =>
    refine ⟨r _ e.1,fun i => ?_⟩
    apply ih
    have t := (e.2 i).add ((ih e.pred).mul (w.dir i ε))
    rwa [w.act_mul,sub_add_cancel] at t

theorem cancel (r : Cancels J ε) (e : ε • g ∈ w.space J) : g ∈ w.space J :=
  fun k => (e k).cancel r

theorem constant (h : g ∈ w.space J) : g 0 ∈ J := h 0

theorem act_mem (h : g ∈ w.space J) (i : ι) : w.act i g ∈ w.space J :=
  fun k => (h (k+1)).2 i

theorem horizontal (h : g 0 ∈ J) (e : ∀ i, w.act i g = 0) : g ∈ w.space J := by
  intro k
  cases k with
  | zero => exact h
  | succ k =>
    refine ⟨h,fun i => ?_⟩
    rw [e]
    exact through.zero _ _ _

end Transport

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
