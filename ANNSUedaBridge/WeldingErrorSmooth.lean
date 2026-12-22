module

public import ANNSUedaBridge.WeldingWeightedSmooth

/-! # ANNS III.3.11. Two extra jet orders suffice for the reflected equation. -/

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

theorem jet_error_eq (a : ContDiff ℝ ∞ φ) (h : ℂ → ℂ) (n : ℕ) :
    upperError h (arcJet φ (n+2)) =
      weightedJet h (arcJet φ (n+2)) 1 n * arcError φ (n+2) := by
  ext1 z
  rw [upperError,Pi.mul_apply,weightedJet,upperCut,upperCut,CR₂_jet a]
  split_ifs
  · rw [show 1+(n+1) = n+2 by omega,iteratedDeriv_one];ring
  rw [zero_mul]

theorem jet_error_smooth (a : ContDiff ℝ ∞ φ)
    (t : DiskControl h (arcJet φ (n+2)) c) :
    ContDiffAt ℝ n (upperError h (arcJet φ (n+2))) 0 := by
  rw [jet_error_eq a]
  exact (t.weight_smooth 1 n).mul ((arcError_smooth a _).contDiffAt.of_le (by simp))

theorem JordanDisk.smooth_inverse (b : JordanDisk f)
    (i : Biholomorphic g h ocean (filled f)ᶜ) (v : Tendsto g (cocompact ℂ) (cocompact ℂ))
    (m : x ∈ edge f) : ExtendsFrom (filled f)ᶜ h x := by
  apply b.extends_of_arc m
  intro φ d a n
  obtain ⟨L,w⟩ := a.straightens (n+2)
  obtain ⟨c,k,l⟩ := w.control b i v
  exact ⟨n+2,w.reflected_extension b i v
    (jet_error_smooth (n:=n+1) a.smooth k) (jet_error_smooth (n:=n+1) a.smooth l)⟩

end Welding
end
end ANNS.ChapterIII.Dynamics
