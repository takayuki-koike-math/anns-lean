module

public import ANNS.ChapterIII.MarkedCoefficient

/-! # ANNS III.2.71–72. Detecting the order of an ideal by one transverse derivative and its restriction -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2250000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked

open Set IsLocalRing
open scoped Classical nonZeroDivisors
variable {A B : Type} [CommRing A] [CommRing B] {D P Q : Ideal A}
    {a x : A} {ι : Type} {m n k d : ℕ}

open SurfaceDescent.Curve
variable {α : ℂ →+* A} {β : ℂ →+* B} {f : A →+* B}

variable {z v : A} {δ : FieldDer α}
open SurfaceDescent (cancel_unit)

/-- The operator z∂+j acts invertibly on every associated graded
piece in the normal direction, for j positive. -/
theorem vertical (hz : z ∈ P) (hu : IsUnit (δ z))
    (e : (↑(k+1 : ℕ) * δ z) * v + z * δ v ∈ P ^ n) : v ∈ P ^ n := by
  induction n generalizing k v with
  | zero => simp
  | succ n ih =>
    have hv := ih (Ideal.pow_le_pow_right (Nat.le_succ _) e)
    have hd := δ.estimate e
    let c : A := ↑(k+1 : ℕ) * δ z
    have he : (↑(k+1+1 : ℕ) * δ z) * δ v + z * δ (δ v) ∈ P ^ n := by
      have ht := (P ^ n).sub_mem hd ((P ^ n).mul_mem_right (δ c) hv)
      have hr : δ (c * v + z * δ v) - v * δ c =
          (↑(k+1+1 : ℕ) * δ z) * δ v + z * δ (δ v) := by
        rw [δ.add,δ.mul c v,δ.mul z (δ v)]
        dsimp only [c]
        push_cast
        ring
      exact hr ▸ ht
    have hv' := ih he
    have g := (P ^ (n+1)).sub_mem e (show z * δ v ∈ P ^ (n+1) by
      rw [pow_succ']
      exact Ideal.mul_mem_mul hz hv')
    rw [add_sub_cancel_right,mul_comm] at g
    exact cancel_unit ((cast_unit α k).mul hu) g

theorem lift_order (hz : z ∈ P) (hu : IsUnit (δ z))
    (ha : a ∈ P ^ (n+1) ⊔ Ideal.span {z}) (he : δ a ∈ P ^ n) :
    a ∈ P ^ (n+1) := by
  obtain ⟨u,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp ha
  obtain ⟨v,rfl⟩ := Ideal.mem_span_singleton.mp hw
  rw [δ.add,δ.mul,add_comm (z * _),mul_comm v] at he
  have ht := (P ^ n).sub_mem he (δ.estimate hv)
  rw [add_sub_cancel_left] at ht
  have hm : v ∈ P ^ n :=
    vertical (k := 0) hz hu (by simpa only [Nat.zero_add,Nat.cast_one,one_mul] using ht)
  exact Ideal.add_mem _ hv (by rw [pow_succ']; exact Ideal.mul_mem_mul hz hm)

theorem lift_ideal (hz : z ∈ P) (hu : IsUnit (δ z)) (he : ∀ a ∈ D, δ a ∈ D ⊔ Q)
    (hD : D ≤ P ^ (n+1) ⊔ Ideal.span {z}) (hQ : Q ≤ P ^ n) :
    D ≤ P ^ (n+1) := by
  induction n with
  | zero =>
    rw [pow_one] at hD ⊢
    exact hD.trans (sup_le le_rfl ((Ideal.span_singleton_le_iff_mem _).mpr hz))
  | succ n ih =>
    have hv := ih (hD.trans (sup_le_sup (Ideal.pow_le_pow_right (Nat.le_succ _)) le_rfl))
      (hQ.trans (Ideal.pow_le_pow_right (Nat.le_succ _)))
    exact fun a ha => lift_order hz hu (hD ha) (sup_le hv hQ (he a ha))

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
