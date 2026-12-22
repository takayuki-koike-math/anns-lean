module

public import ANNSUedaBridge.WeldingSmoothBranch

/-! # ANNS III.3.11. Inverse regularity implies the boundary extension theorem. -/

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

theorem inverse_branch (p : JordanDisk f) (q : Biholomorphic g h ocean (filled f)ᶜ)
    (a : ∀ x ∈ edge f, ConformalUpTo h (filled f)ᶜ x) (hy : y ∈ rim) :
    SmoothBranch (traceLimit ocean g) y ∧ traceLimit (filled f)ᶜ h (traceLimit ocean g y) = y := by
  obtain ⟨x,hx,rfl⟩ := trace_surj p q a hy
  constructor
  · intro n
    obtain ⟨L,F,c,b,u,j,k,_⟩ := (a x hx).inverse_at p q hx n
    exact ⟨L,F,c,by rwa [u],j,k⟩
  obtain ⟨L,F,_,_,u,_,k,_⟩ := (a x hx).inverse_at p q hx 0
  rw [k.eq_of_nhdsWithin (rim_out hy),u]

theorem inverse_extension (p : JordanDisk f) (q : Biholomorphic g h ocean (filled f)ᶜ)
    (a : ∀ x ∈ edge f, ConformalUpTo h (filled f)ᶜ x) :
    EqOn (traceLimit ocean g) g ocean ∧ ContinuousOn (traceLimit ocean g) outside ∧
      Loop (traceLimit ocean g) := by
  have j {u : ℂ} (hu : u ∈ rim) := inverse_branch p q a hu
  have e := traceLimit_on q.forward.differentiableOn.continuousOn
  refine ⟨e,?_,?_,fun _ hy => (j hy).1.angular hy,fun _ hy => (j hy).1.regular hy⟩
  · intro y hy
    rcases (show 1 ≤ ‖y‖ from hy).eq_or_lt with v|v
    · obtain ⟨L,F,c,_,_,k⟩ := (j (show y ∈ rim from v.symm)).1 0
      exact c.continuousAt.continuousWithinAt.congr_of_eventuallyEq k (k.eq_of_nhdsWithin hy)
    have w := q.source.mem_nhds (show y ∈ ocean from v)
    exact ((q.forward _ v).continuousAt.congr
      (show g =ᶠ[𝓝 y] traceLimit ocean g by
        filter_upwards [w] with z hz; exact (e hz).symm)).continuousWithinAt
  intro y hy z hz w
  exact (j hy).2.symm.trans ((congrArg (traceLimit (filled f)ᶜ h) w).trans (j hz).2)

theorem boundaryValues_of_inverse
    (v : ∀ f g h : ℂ → ℂ, JordanDisk f → f 0 = 0 →
      Biholomorphic g h ocean (filled f)ᶜ → Tendsto g (cocompact ℂ) (cocompact ℂ) →
      ∀ x ∈ edge f, ConformalUpTo h (filled f)ᶜ x) : BoundaryValues :=
  fun f g h p j q m => ⟨_,inverse_extension p q (v f g h p j q m)⟩

end Welding
end
end ANNS.ChapterIII.Dynamics
