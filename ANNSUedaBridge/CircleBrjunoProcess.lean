module

public import ANNSUedaBridge.CircleBrjunoApprox

/-! # ANNS III.3.11. Construction and telescoping bound for the successive charts. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace CircleKAM
open Brjuno
variable {θ A B C M R r s d q k x y : ℝ} {n j i m : ℕ}
open Complex Renormalization MeasureTheory
open scoped ComplexConjugate
variable {z w : ℂ} {F G H U : ℂ → ℂ} {l p : ℤ}
variable {f H₀ X : CircleDeg1Lift}
variable {V : CircleDeg1Liftˣ} {W : ℝ}

variable {t ν ε : ℝ}
variable {K : ℕ → ℂ → ℂ}

structure Process (F : ℂ → ℂ) (θ t : ℝ) (i : ℕ) (K : ℕ → ℂ → ℂ) : Prop where
  genuine : ∀ n, Approx F θ t (i+n) (K n)
  close : ∀ n, ∀ z ∈ band (36*t), ‖K (n+1) z - K n z‖ ≤ debit θ (i+n)

theorem Room.sequence (h : Room θ t i) (g : Data V F θ (48*t))
    (b : ∀ z ∈ band (48*t), ‖F z - (z+θ)‖ ≤ wt (level i) 64) :
    ∃ K, Process F θ t i K := by
  let P := fun n : ℕ => {H // Approx F θ t (i+n) H}
  have u (n : ℕ) (H : P n) :
      ∃ L : P (n+1), ∀ z ∈ band (36*t), ‖L.val z - H.val z‖ ≤ debit θ (i+n) := by
    obtain ⟨L,a,s⟩ := H.property.upgrade (h.later (Nat.le_add_right _ _)) g
    exact ⟨⟨L,a⟩,s⟩
  choose f hf using u
  let a : P 0 := ⟨id,h.start b⟩
  let X : ∀ n, P n := Nat.rec (motive := P) a f
  exact ⟨fun n => (X n).val,fun n => (X n).property,fun n => hf n (X n)⟩

theorem Process.travel (p : Process F θ t i K) (h : Room θ t i) (l : m ≤ n)
    (hz : z ∈ band (36*t)) :
    dist (K n z) (K m z) ≤ reserve θ (i+m) - reserve θ (i+n) := by
  induction n, l using Nat.le_induction with
  | base => simp
  | succ n _ ih =>
    apply (dist_triangle _ (K n z) _).trans
    have u := p.close n _ hz
    rw [← dist_eq_norm] at u
    rw [← Nat.add_assoc]
    linarith [reserve_step h.irr h.arith (i+n)]

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
