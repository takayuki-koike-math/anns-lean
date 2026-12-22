module

public import ANNS.ChapterIII.PositiveBoundaryPlane

/-! # ANNS III.2.148. A regular supporting hypersurface and a local holomorphic pole -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Cartan.Boundary.Supporting

open Filter Metric Set ComplexTangent Hypersurface Defining NormalCoordinates
open scoped ContDiff Topology Matrix ComplexOrder
variable {m : ℕ} {x : H (m+1)} {Ω : Opens (H (m+1))} {ρ : H (m+1) → ℝ}
variable {r : Fin m → ℝ} {R : Base m → ℝ} {A : Adapted ρ x r}

namespace Chart

variable (a : Chart Ω ρ x r)

def support (y : H (m+1)) := a.phi.symm y (Fin.last m)

theorem support_zero : a.support x = 0 := by rw [support,a.origin]; rfl

theorem support_analytic : AnalyticOnNhd ℂ a.support a.phi.target :=
  fun y hy => ((lastCoord m).analyticAt _).comp (a.inverse y hy)

theorem support_regular : fderiv ℂ a.support x ≠ 0 := by
  have d := (a.hol 0 a.source).differentiableAt
  have e : a.support ∘ a.phi =ᶠ[𝓝 0] (lastCoord m) := by
    filter_upwards [a.phi.open_source.mem_nhds a.source] with w hw
    rw [Function.comp_apply,support,a.phi.left_inv hw]
    rfl
  have k := ((lastCoord m).hasFDerivAt.congr_of_eventuallyEq e).fderiv
  rw [fderiv_comp _ (a.support_analytic _ (a.phi.map_source a.source)).differentiableAt d] at k
  intro h
  have t : fderiv ℂ a.support (a.phi 0) = 0 :=
    (congrArg (fderiv ℂ a.support) a.center).trans h
  rw [t] at k
  have r : (0:ℂ) = 1 := DFunLike.congr_fun k (1 : H (m+1))
  exact zero_ne_one r

theorem support_touch (h : ∀ i, 0 < r i) :
    ∀ᶠ y in 𝓝 x, y ∈ closure (Ω : Set (H (m+1))) → a.support y = 0 → y = x := by
  have e : Tendsto a.phi.symm (𝓝 x) (𝓝 0) := by
    simpa only [a.origin] using (a.inverse x a.target).continuousAt.tendsto
  filter_upwards [e.eventually (a.supporting h),a.phi.open_target.mem_nhds a.target]
    with y hy i c b
  have j := hy (by rw [a.phi.right_inv i]; exact c) b
  exact (a.phi.right_inv i).symm.trans ((congrArg a.phi j).trans a.center)

theorem support_inside (s : Side Ω ρ x) (h : ∀ i, 0 < r i) :
    ∀ᶠ y in 𝓝[Ω] x, a.support y ≠ 0 := by
  have i := s.defines.mem
  rw [Ω.isOpen.frontier_eq] at i
  filter_upwards [(a.support_touch h).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
    with y hy j b
  have e := hy (subset_closure j) b
  exact i.2 (e ▸ j)

theorem pole (s : Side Ω ρ x) (h : ∀ i, 0 < r i) :
    (∀ᶠ y in 𝓝[Ω] x, AnalyticAt ℂ (fun z => (a.support z)⁻¹) y) ∧
      Tendsto (fun y => ‖(a.support y)⁻¹‖) (𝓝[Ω] x) atTop := by
  have i := a.support_inside s h
  constructor
  · filter_upwards [i,mem_nhdsWithin_of_mem_nhds
      (a.phi.open_target.mem_nhds a.target)] with y hy b
    exact (a.support_analytic y b).inv hy
  · have e : Tendsto (fun y => ‖a.support y‖) (𝓝[Ω] x) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,i.mono fun _ hy => norm_pos_iff.mpr hy⟩
      have t := (a.support_analytic x a.target).continuousAt.tendsto.norm
      rw [a.support_zero,norm_zero] at t
      exact t.mono_left nhdsWithin_le_nhds
    simp only [norm_inv]
    exact tendsto_inv_nhdsGT_zero.comp e

end Chart

theorem positive_pole (a : Side Ω ρ x) (l : IsEigenlist ρ x r) (h : ∀ i, 0 < r i) :
    ∃ g : H (m+1) → ℂ, AnalyticAt ℂ g x ∧ g x = 0 ∧ fderiv ℂ g x ≠ 0 ∧
      (∀ᶠ y in 𝓝 x, y ∈ closure (Ω : Set (H (m+1))) → g y = 0 → y = x) ∧
      (∀ᶠ y in 𝓝[Ω] x, AnalyticAt ℂ (fun z => (g z)⁻¹) y) ∧
      Tendsto (fun y => ‖(g y)⁻¹‖) (𝓝[Ω] x) atTop := by
  obtain ⟨c⟩ := chart_exists a l
  exact ⟨c.support,c.support_analytic x c.target,c.support_zero,c.support_regular,
    c.support_touch h,c.pole a h⟩

end ANNS.ChapterIII.Cartan.Boundary.Supporting
