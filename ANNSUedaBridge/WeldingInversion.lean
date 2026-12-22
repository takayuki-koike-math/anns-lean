module

public import ANNSUedaBridge.WeldingMotionBall

/-! # ANNS III.3.11. Invert the exterior, including infinity. -/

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

def inverted (U : Set ℂ) := {z : ℂ | z = 0 ∨ z⁻¹ ∉ U}

def basin (f : ℂ → ℂ) := inverted (filled f)

def shell (f : ℂ → ℂ) := inverted (domain f)

theorem inv_limit : Tendsto Inv.inv (𝓝[≠] (0:ℂ)) (cocompact ℂ) := by
  rw [← Metric.cobounded_eq_cocompact]
  exact tendsto_inv₀_nhdsNE_zero

theorem inverted_open (h : IsCompact U) : IsOpen (inverted U) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  by_cases m : z = 0
  · subst z
    filter_upwards [eventually_nhdsWithin_iff.mp
      (inv_limit.eventually h.compl_mem_cocompact)] with y q
    exact or_iff_not_imp_left.mpr fun w => q w
  have t : ContinuousAt Inv.inv z := continuousAt_id.inv₀ m
  filter_upwards [t.eventually_mem (h.isClosed.isOpen_compl.mem_nhds
    (show z⁻¹ ∉ U from hz.resolve_left m))] with y b
  exact Or.inr b

theorem inverted_closed (h : IsOpen U) : IsClosed (inverted U) := by
  rw [← isOpen_compl_iff]
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  have b : z ≠ 0 := fun q => hz (Or.inl q)
  have c : z⁻¹ ∈ U := by_contra fun q => hz (Or.inr q)
  have t : ContinuousAt Inv.inv z := continuousAt_id.inv₀ b
  filter_upwards [isOpen_ne.mem_nhds b,t.eventually_mem (h.mem_nhds c)] with y a j
  exact fun i => (i.resolve_left a) j

theorem basin_zero (f : ℂ → ℂ) : 0 ∈ basin f := Or.inl rfl

theorem basin_sub : basin f ⊆ shell f :=
  fun _ h => h.imp_right fun m i => m (image_mono ball_inside i)

theorem outside_basin (h : x ∉ basin f) : x ≠ 0 ∧ x⁻¹ ∈ filled f :=
  ⟨fun b => h (Or.inl b),by_contra fun m => h (Or.inr m)⟩

theorem JordanDisk.open_basin (p : JordanDisk f) : IsOpen (basin f) :=
  inverted_open p.precompact

theorem JordanDisk.closed_shell (p : JordanDisk f) : IsClosed (shell f) :=
  inverted_closed p.open_domain

end Welding
end
end ANNS.ChapterIII.Dynamics
