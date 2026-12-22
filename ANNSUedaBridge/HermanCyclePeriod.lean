module

public import ANNSUedaBridge.HermanCycleBounded

/-! # ANNS III.3.11. The integer displacement and period depend on depth alone. -/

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
def digitNat (A : ℝ) : ℕ := ⌊A⌋₊

theorem digitNat_pos (l : 1 < A) : 0 < digitNat A :=
  Nat.floor_pos.mpr l.le

def transfer (A : ℝ) (e : ℕ × ℕ) : ℕ × ℕ := (e.2,e.1 + digitNat A * e.2)

def labels (θ : ℝ) (k : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,1)
  | i+1 => transfer (alpha θ (k-(i+1)))⁻¹ (labels θ k i)

def label (θ : ℝ) (n k : ℕ) := labels θ k (k-n)

theorem label_self (θ : ℝ) (k : ℕ) : label θ k k = (0,1) := by
  simp only [label,Nat.sub_self,labels]

theorem label_next (θ : ℝ) (l : n < k) :
    label θ n k = transfer (alpha θ n)⁻¹ (label θ (n+1) k) := by
  unfold label
  rw [show k-n = k-(n+1)+1 by omega,labels,show k-(k-(n+1)+1) = n by omega]

def Hit (θ : ℝ) (ν : ℕ → ℝ) (k : ℕ) := 1000 * ν (k+1) ≤ (alpha θ k)⁻¹

def Mark (θ : ℝ) (n k : ℕ) (F : ℂ → ℂ) : Prop :=
  Loop F (label θ n k).1 (label θ n k).2 (ceiling θ n k)
end Herman
end
end ANNS.ChapterIII.Dynamics
