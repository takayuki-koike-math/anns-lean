module

public import ANNSUedaBridge.WeldingInverseTrace

/-! # ANNS III.3.11. Nondegenerate boundary inversion in every finite order. -/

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

theorem ConformalUpTo.limits (a : ConformalUpTo h (filled f)ᶜ x)
    (p : JordanDisk f) (q : Biholomorphic g h ocean (filled f)ᶜ) (m : x ∈ edge f) :
    traceLimit (filled f)ᶜ h x ∈ rim ∧ ContinuousWithinAt (traceLimit (filled f)ᶜ h) (edge f) x := by
  obtain ⟨F,d,_,c,_,e⟩ := a 0
  have v : edge f ⊆ closure (filled f)ᶜ := by rw [← p.outer_edge];exact frontier_subset_closure
  have z := traceLimit_eq c.continuousAt e (v m)
  refine ⟨z.symm ▸ edge_image p q m c.continuousAt e,?_⟩
  exact c.continuousAt.continuousWithinAt.congr_of_eventuallyEq
    ((traceLimit_germ (ext_cont c) e).filter_mono (nhdsWithin_mono _ v)) z

theorem ConformalUpTo.inverse_at (a : ConformalUpTo h (filled f)ᶜ x)
    (p : JordanDisk f) (q : Biholomorphic g h ocean (filled f)ᶜ) (m : x ∈ edge f) (n : ℕ) :
    let y := traceLimit (filled f)ᶜ h x
    ∃ L F : ℂ → ℂ, ContDiffAt ℝ (n + 1 : ℕ) L y ∧ ContDiffAt ℝ (n + 1 : ℕ) F x ∧ L y = x ∧
      (∀ᶠ z in 𝓝 y, F (L z) = z) ∧ traceLimit ocean g =ᶠ[𝓝[outside] y] L ∧
      (∀ᶠ z in 𝓝[rim] y, L z ∈ edge f ∧ traceLimit (filled f)ᶜ h (L z) = z) := by
  obtain ⟨F,d,hd,c,i,e⟩ := a n
  have w : x ∈ closure (filled f)ᶜ := by rw [p.outer_close]; exact p.exclude m
  dsimp only
  rw [traceLimit_eq c.continuousAt e w]
  obtain ⟨L,b,u,j,k⟩ := real_inverse c i hd (by simp)
  have t : Tendsto L (𝓝 (F x)) (𝓝 x) := by simpa only [u] using b.continuousAt.tendsto
  have r := inverse_side p q m (ext_cont c) e t (ext_cont b) j k
  have v := traceLimit_germ (ext_cont b) r
  rw [ocean_closed] at v
  exact ⟨L,F,b,c,u,k,v,inverse_trace p q (ext_cont c) e t (ext_cont b) k r⟩

end Welding
end
end ANNS.ChapterIII.Dynamics
