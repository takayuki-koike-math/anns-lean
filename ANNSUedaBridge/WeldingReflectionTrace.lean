module

public import ANNSUedaBridge.WeldingReflectionControl

/-! # ANNS III.3.11. Boundary moduli along the normal coordinate tracks. -/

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


theorem Straightens.no_jump (a : Straightens f F L x d) (b : JordanDisk f)
    (i : Biholomorphic g h ocean (filled f)ᶜ) (v : Tendsto g (cocompact ℂ) (cocompact ℂ)) :
    ∀ᶠ p in 𝓝 (0:ℝ), NoJump (seamReflect (h ∘ F)) p := by
  have c : Tendsto Complex.ofReal (𝓝 0) (𝓝 0) := by simpa using Complex.continuous_ofReal.tendsto 0
  filter_upwards [c.eventually (eventually_eventually_nhds.mpr (a.above b))] with p hp
  have w : Tendsto (F ∘ track p) (𝓝[>] 0) (𝓝[(filled f)ᶜ] (F p)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(a.jet.continuous.tendsto _).comp (track_plus p),?_⟩
    filter_upwards [self_mem_nhdsWithin,(track_plus p).eventually hp] with s hs t
    exact t (by rwa [track_im])
  exact jump_of_norm ((modulus_one i v (a.real p)).comp w)

theorem Straightens.equation (a : Straightens f F L x d) (b : JordanDisk f)
    (i : Biholomorphic g h ocean (filled f)ᶜ) :
    ∀ᶠ z in 𝓝 (0:ℂ), z.im ≠ 0 → DifferentiableAt ℝ (seamReflect (h ∘ F)) z ∧
      CR₂ (seamReflect (h ∘ F)) z = seamError h F z := by
  filter_upwards [a.above b,conj_zero.eventually (a.above b)] with z u w l
  rcases lt_or_gt_of_ne l with m|m
  · have e := w (by rw [Complex.conj_im];exact neg_pos.mpr m)
    exact seam_neg m (a.jet.differentiable (by simp) _)
      ((i.backward _ e).differentiableAt.inv (ocean_ne (i.invMap e)))
  exact seam_pos m (a.jet.differentiable (by simp) _) (i.backward _ (u m)).differentiableAt

theorem Straightens.reflected_extension (a : Straightens f F L x d) (b : JordanDisk f)
    (i : Biholomorphic g h ocean (filled f)ᶜ) (v : Tendsto g (cocompact ℂ) (cocompact ℂ))
    (u : ContDiffAt ℝ n (upperError h F) 0)
    (k : ContDiffAt ℝ n (upperError (fun y => (h y)⁻¹) F) 0) :
    ∃ G : ℂ → ℂ, ContDiffAt ℝ n G 0 ∧ G =ᶠ[𝓝[upperSide] 0] h ∘ F := by
  obtain ⟨G,c,e⟩ := extend_across (seamError_smooth u k) (a.seam_bound b i v)
    (a.no_jump b i v) (a.equation b i)
  refine ⟨G,c,e.trans ?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact ite_eq_left (show 0 < z.im from hz)

end Welding
end
end ANNS.ChapterIII.Dynamics
