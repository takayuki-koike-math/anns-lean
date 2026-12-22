module

public import ANNSUedaBridge.HermanIteration

/-! # ANNS III.3.13. Linearization by the differential-invariant method. -/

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

namespace Schwarzian.Space
open Schroeder

variable {s t n m : ℕ} {a b u v : H} {x z μ : ℂ} {c : ℝ} {f g : ℂ → ℂ} {p : Schroeder.Series}

variable {δ : ℂ} {r : ℝ} {U : Set H} {T : H → H}

/-- Existence does not use the general majorant comparison. -/
theorem linearize (w : Gap μ c) (m : μ ≠ 0) (p : Schwarzian.Jet f μ) :
    ∃ h, Linearizing f μ h := by
  obtain ⟨_,h⟩ := (p.regular m).schwarzian
  obtain ⟨r,t,u⟩ := iteration w p m h
  have e : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr t.ne'
  obtain ⟨_,a,_,_,_,v,_⟩ := u r e (by rw [Complex.norm_of_nonneg t.le])
  exact ⟨_,v⟩

end Schwarzian.Space

open Schwarzian in
/-- Remark III.3.13(iii). Herman's direct contraction proof under the specified
quadratic small-divisor bound, with the uniqueness from the formal recursion. -/
theorem remark_3_13 {f : ℂ → ℂ} {μ : ℂ} {c : ℝ} (h : AnalyticAt ℂ f 0)
    (p : f 0 = 0) (d : deriv f 0 = μ) (m : μ ≠ 0) (w : Gap μ c) :
    ∃ h, Linearizing f μ h ∧ ∀ g, Linearizing f μ g → g =ᶠ[𝓝 0] h := by
  have t : Schroeder.Nonresonant μ := ⟨m,w.no_root⟩
  obtain ⟨g,b,q,u⟩ := Schwarzian.remove h p d (t.sub_ne le_rfl)
  obtain ⟨k,r⟩ := Space.linearize w m q
  have a := transfer u r
  obtain ⟨_,hp⟩ := h
  exact ⟨_,a,fun _ v => Schroeder.unique hp p d t v a⟩

end
end ANNS.ChapterIII.Dynamics
