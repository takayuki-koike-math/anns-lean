module

public import ANNSUedaBridge.HermanRowsLocal

/-! # ANNS III.3.11. Choice of an absolute tolerance, independent of the height. -/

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
open Renormalization Complex
open scoped ComplexConjugate
variable {A H M N r u v y x : ℝ} {z w a b c d : ℂ}
  {F G J U : ℂ → ℂ} {f g h : ℝ → ℂ}
def price (N : ℝ) := 2048*N*Real.exp 1

def choiceBound (N ε : ℝ) := ε ≤ 1/100000 ∧ price N * ε ≤ 1/20000

theorem Slopes.tolerance (p : Slopes N) : ∃ ε, 0 < ε ∧ choiceBound N ε := by
  have t : 0 < price N := by
    have := p.change.pos
    unfold price
    positivity
  refine ⟨min (1/100000) ((1/20000)/price N),by positivity,min_le_left _ _,?_⟩
  rw [mul_comm,← le_div_iff₀ t]
  exact min_le_right _ _

variable {ε : ℝ}

theorem cost_identity (N ε : ℝ) (s : 0 < H) :
    H * (8 * rowMass N (2*(ε/H^2))) = price N * ε / H := by
  unfold price rowMass
  field_simp
  ring

theorem choiceBound.pay (b : choiceBound N ε) (s : 1 ≤ H) :
    H * (8 * rowMass N (2*(ε/H^2))) ≤ 1/20000 := by
  have t := zero_lt_one.trans_le s
  rw [cost_identity N ε t,div_le_iff₀ t]
  linarith [b.2]

theorem choiceBound.size (b : choiceBound N ε) (s : 1 ≤ H) :
    2*(ε/H^2) ≤ 1/20000 := by
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith [one_le_pow₀ s (n:=2),b.1]
end Herman
end
end ANNS.ChapterIII.Dynamics
