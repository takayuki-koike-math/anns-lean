module

public import ANNSUedaBridge.HermanVisitShrink
public import ANNSUedaBridge.HermanStripRepresentatives

/-! # ANNS III.3.11. A closed complex orbit modulo an integer translation. -/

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
namespace Herman
open Brjuno Renormalization
variable {θ x y z D C A B R r s t u v w L : ℝ} {m n k i j N : ℕ}
open CircleKAM CircleDeg1Lift Complex
variable {V W U : CircleDeg1Liftˣ} {F G H J : ℂ → ℂ} {a b d h ξ ζ : ℂ} {q p : ℕ}
  {f : ℕ → ℂ → ℂ} {ν : ℕ → ℝ}
/-- The period and total integer displacement are fixed before taking limits.
Only the height of the finite orbit is bounded here. -/
def Loop (F : ℂ → ℂ) (p q : ℕ) (r : ℝ) : Prop :=
  0 < q ∧ ∃ z : ℂ, (∀ i ≤ q, F^[i] z ∈ band r) ∧ F^[q] z = z+p

theorem Loop.weaken (u : Loop F p q r) (l : r ≤ s) : Loop F p q s := by
  obtain ⟨j,z,m,e⟩ := u
  exact ⟨j,z,fun i t => band_mono l (m i t),e⟩

theorem loop_seed (a : ξ ∈ band r) (e : F ξ = ξ) : Loop F 0 1 r := by
  refine ⟨by decide,ξ,?_,by simpa using e⟩
  intro i h
  interval_cases i <;> simpa [e] using a

theorem BandLift.iterate_shift (v : BandLift V F R) (n : ℤ) (l : r ≤ R)
    (b : ∀ i ≤ q, F^[i] ξ ∈ band r) (j : k ≤ q) :
    F^[k] (ξ+n) = F^[k] ξ+n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply',ih (Nat.le_of_succ_le j),iterate_succ_apply',
      v.shift (band_mono l (b _ (Nat.le_of_succ_le j)))]
end Herman
end
end ANNS.ChapterIII.Dynamics
