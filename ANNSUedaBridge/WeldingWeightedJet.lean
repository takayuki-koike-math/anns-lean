module

public import ANNSUedaBridge.WeldingLocalControl

/-! # ANNS III.3.11. Absorbing the cost of Cauchy estimates by powers of the height. -/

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

namespace Welding
variable {f g h k u v : ℂ → ℂ} {x y z d e μ : ℂ} {r : ℝ} {U V : Set ℂ}

open ANNS.ChapterIII.SmallCycles

open scoped ContDiff
variable {l m n : ℂ → ℂ}

open scoped ComplexConjugate
variable {a b : ℂ}

variable {R δ ε B t : ℝ} {pole : ℝ → ℂ}

variable {P F G : ℂ → ℂ}

variable {s u₀ v₀ : ℝ}
open ANNS.ChapterIII
variable {L : ℂ → ℂ} {N : WithTop ℕ∞}

open Complex (I)
variable {φ ψ : ℝ → ℂ} {n m₁ : ℕ}

open MeasureTheory
open ANNS.ChapterII.CauchyOperator
open ANNS.ChapterIII.Uniformization.Planar
open scoped ENNReal
variable {D : Set ℂ} {u : ℂ → ℝ}

open scoped ComplexConjugate
variable {p q p₁ p₂ q₁ q₂ : ℝ}

variable {j : ℕ} {c : ℝ}

def weightedJet (h F : ℂ → ℂ) (j n : ℕ) :=
  upperCut fun z => vertical z ^ (j + (n+1)) * iteratedDeriv j h (F z)

theorem DiskControl.weight_bound (a : DiskControl h F c) (j n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z in 𝓝 (0:ℂ), ‖weightedJet h F j n z‖ ≤ C * |z.im|^(n+1) := by
  have p := a.pos
  let C : ℝ := j.factorial * 2 / c^j
  have hc : 0 < C := by unfold C;positivity
  refine ⟨C,hc,?_⟩
  filter_upwards [a.estimate j] with z b
  rw [weightedJet,upperCut]
  split_ifs with w
  · rw [norm_mul,norm_pow,norm_vertical,abs_of_pos w]
    apply (mul_le_mul_of_nonneg_left (b w) (pow_nonneg w.le _)).trans
    rw [pow_add,mul_pow]
    unfold C
    apply le_of_eq
    field_simp
  rw [norm_zero];positivity

theorem DiskControl.weight_cont (a : DiskControl h F c) (j n : ℕ) :
    ContinuousAt (weightedJet h F j n) 0 := by
  obtain ⟨C,_,v⟩ := a.weight_bound j n
  rw [ContinuousAt,show weightedJet h F j n 0 = 0 by simp [weightedJet,upperCut]]
  apply squeeze_zero_norm' v
  simpa using! (((Complex.continuous_im.tendsto 0).abs.pow (n+1)).const_mul C)

end Welding
end
end ANNS.ChapterIII.Dynamics
