module

public import ANNS.ChapterIII.SquareRamification
public import Mathlib.Analysis.Complex.Convex

/-! # ANNS III.2.42. Connectedness over every punctured disc by an exponential parametrization -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace Atlas

variable {A : Atlas X} {B : Atlas Y} {C : Atlas Z} {F : X → Y} {G : Y → Z}
    {x : X} {f g : X → ℂ}
variable {U V W : Opens X} {S T : Set X}

namespace Ramification

namespace Square

open Metric

def punctured (r : ℝ) := ball (0:ℂ) r \ {0}

theorem punctured_open (r : ℝ) : IsOpen (punctured r) := isOpen_ball.sdiff isClosed_singleton

theorem punctured_iff {z : ℂ} {r : ℝ} : z ∈ punctured r ↔ ‖z‖ < r ∧ z ≠ 0 := by
  simp only [punctured,Set.mem_sdiff,mem_ball,dist_zero_right,Set.mem_singleton_iff,ne_eq]

theorem halfplane {r : ℝ} (hr : 0 < r) :
    Complex.exp '' {z : ℂ | z.re < Real.log r} = punctured r := by
  ext w
  rw [punctured_iff]
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨by rw [Complex.norm_exp]; exact (Real.lt_log_iff_exp_lt hr).mp hz,Complex.exp_ne_zero _⟩
  rintro ⟨h,hw⟩
  refine ⟨Complex.log w,?_,Complex.exp_log hw⟩
  change (Complex.log w).re < _
  rw [Complex.log_re]
  exact Real.log_lt_log (norm_pos_iff.mpr hw) h

theorem punctured_connected {r : ℝ} (hr : 0 < r) : IsConnected (punctured r) := by
  rw [← halfplane hr]
  have he : {z : ℂ | z.re < Real.log r}.Nonempty :=
    ⟨((Real.log r - 1 : ℝ) : ℂ),by simp⟩
  exact ((convex_halfSpace_re_lt _).isConnected he).image _ Complex.continuous_exp.continuousOn

theorem preimage (r : ℝ) : sq ⁻¹' punctured r = punctured (Real.sqrt r) := by
  ext z
  rw [Set.mem_preimage,punctured_iff,punctured_iff,sq,norm_pow,Real.lt_sqrt (norm_nonneg _)]
  exact and_congr_right' ⟨fun h e ↦ h (by rw [e]; norm_num),fun h ↦ pow_ne_zero 2 h⟩

theorem connected {r : ℝ} (hr : 0 < r) : IsConnected (sq ⁻¹' punctured r) :=
  (preimage r).symm ▸ punctured_connected (Real.sqrt_pos.mpr hr)

end Square

end Ramification

end Atlas

end ANNS.ChapterIII.ComplexGeometry
