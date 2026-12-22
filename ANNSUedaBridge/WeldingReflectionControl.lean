module

public import ANNSUedaBridge.WeldingSeamError

/-! # ANNS III.3.11. Control near the straightened real axis. -/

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

open scoped ComplexConjugate Interval
variable {p q p₁ p₂ q₁ q₂ : ℝ}


theorem conj_zero : Tendsto (conj : ℂ → ℂ) (𝓝 0) (𝓝 0) := by
  simpa using (Complex.continuous_conj.tendsto 0)

theorem reflect_bound (a : ∀ᶠ z in 𝓝 (0:ℂ), 0 < z.im → 1 < ‖f z‖ ∧ ‖f z‖ < 2) :
    ∀ᶠ z in 𝓝 (0:ℂ), ‖seamReflect f z‖ ≤ 2 := by
  filter_upwards [a,conj_zero.eventually a] with z h i
  unfold seamReflect
  split_ifs with v w
  · exact (h v).2.le
  · have m : 1 < ‖f (conj z)‖ := (i (by rw [Complex.conj_im];exact neg_pos.mpr w)).1
    rw [RCLike.norm_conj,norm_inv]
    exact (inv_lt_one_of_one_lt₀ m).le.trans (by norm_num)
  simp

theorem Straightens.forward_upper (a : Straightens f F L x d) (b : JordanDisk f) :
    Tendsto F (𝓝[upperSide] 0) (𝓝[(filled f)ᶜ] x) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨a.forward.mono_left nhdsWithin_le_nhds,?_⟩
  exact eventually_nhdsWithin_iff.mpr (a.above b)

theorem Straightens.seam_bound (a : Straightens f F L x d) (b : JordanDisk f)
    (i : Biholomorphic g h ocean (filled f)ᶜ) (v : Tendsto g (cocompact ℂ) (cocompact ℂ)) :
    ∀ᶠ z in 𝓝 (0:ℂ), ‖seamReflect (h ∘ F) z‖ ≤ 2 := by
  apply reflect_bound
  refine eventually_nhdsWithin_iff.mp (show ∀ᶠ z in 𝓝[upperSide] (0:ℂ), 1 < ‖(h ∘ F) z‖ ∧ ‖(h ∘ F) z‖ < 2 from ?_)
  have w := a.forward_upper b
  filter_upwards [w self_mem_nhdsWithin,
    ((modulus_one i v a.on_edge).comp w).eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 2))]
    with z hz e
  exact ⟨i.invMap hz,e⟩

end Welding
end
end ANNS.ChapterIII.Dynamics
