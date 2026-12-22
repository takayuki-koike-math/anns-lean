module

public import ANNS.ChapterIII.MarkedEuler

/-! # ANNS III.2.71–72. Recovering membership in powers of a centre by differentiating -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked

open Set IsLocalRing
open scoped Classical nonZeroDivisors
variable {A B : Type} [CommRing A] [CommRing B] {D P Q : Ideal A}
    {a x : A} {ι : Type} {m n k d : ℕ}

open SurfaceDescent.Curve
variable {α : ℂ →+* A} {β : ℂ →+* B} {f : A →+* B}

variable [Fintype ι]

theorem jet_shift (α : ℂ →+* A) (D : Ideal A) (n : ℕ) :
    jet α D (n+1) = jet α (diff α D) n := by
  rw [Nat.add_comm,jet_add]
  rfl

theorem jet_map (e : A ≃+* B) (h : ∀ c, e (α c) = β c) (D : Ideal A) (n : ℕ) :
    jet β (Ideal.map e.toRingHom D) n = Ideal.map e.toRingHom (jet α D n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change diff β (jet β (Ideal.map e.toRingHom D) n) =
      Ideal.map e.toRingHom (diff α (jet α D n))
    rw [ih,diff_map e h]

namespace Frame
variable (w : Frame α P ι)
include w

theorem raise (h : x ∈ P ^ (n+1)) (hd : ∀ i, w.dir i x ∈ P ^ (n+1)) :
    x ∈ P ^ (n+1+1) := by
  have he : w.euler x ∈ P ^ (n+1+1) := by
    rw [pow_succ']
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_mul (w.inside i) (hd i)
  have t := (P ^ (n+1+1)).sub_mem he (w.homogeneous h)
  rw [sub_sub_cancel,mul_comm] at t
  exact SurfaceDescent.cancel_unit (cast_unit α n) t

theorem diff_iff :
    diff α D ≤ P ^ (n+1) ↔ D ≤ P ^ (n+1+1) := by
  refine ⟨fun h z hz => ?_,diff_estimate α⟩
  exact w.raise (h (sub_diff α _ hz)) fun i => h (deriv_mem hz (w.dir i))

theorem powers :
    jet α D k ≤ P ^ (n+1) ↔ D ≤ P ^ (n+1+k) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [jet,w.diff_iff,ih,show n+1+1+k = n+1+(k+1) by omega]

theorem criterion : jet α D k ≤ P ↔ D ≤ P ^ (k+1) := by
  simpa only [zero_add,pow_one,add_comm 1 k] using (w.powers (D := D) (n := 0) (k := k))

theorem sharp (h : D ≤ P ^ (k+1)) (hn : ¬ D ≤ P ^ (k+1+1)) :
    jet α D k ≤ P ∧ ¬ jet α D k ≤ P ^ 2 :=
  ⟨w.criterion.mpr h,fun hd => hn (by
    rw [show k+1+1 = 1+1+k by omega]
    exact (w.powers (n := 1)).mp hd)⟩

end Frame

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
