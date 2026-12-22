module

public import ANNSUedaBridge.HermanEarlyStep
public import ANNSUedaBridge.CircleBrjunoProcess

/-! # ANNS III.3.11. Starting the convergent tail at an already improved coordinate. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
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

theorem InitialRoom.late (h : InitialRoom θ t) (g : Data V F θ (48*t))
    (b : ∀ z ∈ band (48*t), ‖F z - (z+θ)‖ ≤ wt (level 0) 64) :
    ∃ (i : ℕ) (H : ℂ → ℂ), Room θ t i ∧ Approx F θ t i H := by
  obtain ⟨i,hi⟩ := ((reserve_vanish h.irr h.arith).2.eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/8))).exists
  obtain ⟨H,c,w⟩ := h.iterate g b i
  have a : slopeUsed i ≤ variation θ i := by unfold variation; linarith [slope_max i]
  have v : variation θ i ≤ 1/2 := by unfold variation; linarith [reserve_nonneg θ i]
  exact ⟨i,H,⟨h.irr,h.arith,h.pos,h.amount i,by linarith⟩,
    ⟨c.pos,c.analytic,c.real,c.periodic,c.near,fun z hz => (c.tangent z hz).trans a,v⟩,w⟩

theorem Approx.process (a : Approx F θ t i H) (h : Room θ t i) (g : Data V F θ (48*t)) :
    ∃ K, Process F θ t i K := by
  let P := fun n : ℕ => {H // Approx F θ t (i+n) H}
  have u (n : ℕ) (L : P n) :
      ∃ M : P (n+1), ∀ z ∈ band (36*t), ‖M.val z - L.val z‖ ≤ debit θ (i+n) := by
    obtain ⟨M,c,s⟩ := L.property.upgrade (h.later (Nat.le_add_right _ _)) g
    exact ⟨⟨M,c⟩,s⟩
  choose f hf using u
  let X : ∀ n, P n := Nat.rec (motive := P) ⟨H,a⟩ f
  exact ⟨fun n => (X n).val,fun n => (X n).property,fun n => hf n (X n)⟩

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
