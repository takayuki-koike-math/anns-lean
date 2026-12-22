module

public import ANNS.ChapterIII.SamuelTransportBasic

/-! # ANNS III.2.71–72. Closure of transported arrays under scalar combinations -/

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

namespace Transport

theorem through.pred (e : w.through J (k+1) g) : w.through J k g := by
  induction k generalizing g with
  | zero => exact e.1
  | succ k ih => exact ⟨e.1,fun i => ih (e.2 i)⟩

theorem through.add (e : w.through J k g₁) (d : w.through J k g₂) :
    w.through J k (g₁+g₂) := by
  induction k generalizing g₁ g₂ with
  | zero => exact J.add_mem e d
  | succ k ih =>
    refine ⟨J.add_mem e.1 d.1,fun i => ?_⟩
    rw [w.act_add]
    exact ih (e.2 i) (d.2 i)

theorem through.mul (e : w.through J k g) (b : B) :
    w.through J k (b • g) := by
  induction k generalizing g b with
  | zero => exact Ideal.mul_mem_left _ _ e
  | succ k ih =>
    refine ⟨Ideal.mul_mem_left _ b e.1,fun i => ?_⟩
    rw [w.act_mul,sub_eq_add_neg,← neg_smul]
    exact (ih (e.2 i) b).add (ih e.pred _)

theorem through.zero (w : Transport β ι) (J : Ideal B) (k : ℕ) : w.through J k 0 := by
  induction k with
  | zero => exact Ideal.zero_mem _
  | succ k ih =>
    refine ⟨Ideal.zero_mem _,fun i => ?_⟩
    rw [w.act_zero]
    exact ih

def space (w : Transport β ι) (J : Ideal B) : Submodule B (Multiset ι → B) where
  carrier := {g | w.good J g}
  zero_mem' := through.zero _ _
  add_mem' := fun h l k => (h k).add (l k)
  smul_mem' := fun b _ h k => (h k).mul b

theorem good_iff : w.good J g ↔ g ∈ w.space J := Iff.rfl

end Transport

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
