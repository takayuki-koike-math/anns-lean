module

public import ANNS.ChapterI.SphereSmoothHomotopy
public import Mathlib.Analysis.Normed.Module.Connected

/-! # Globally smooth curves joining prescribed points on a sphere

The proved radial-retraction smoothing construction preserves endpoints.
For the actual two-sphere, path connectedness is supplied by mathlib's
dimension theorem, rather than an additional geometric hypothesis.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Metric
open scoped ContDiff Manifold

namespace ANNS.SphereSmoothHomotopy

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {n : ℕ} [Fact (Module.finrank ℝ F=n+1)] [PathConnectedSpace (sphere (0 : F) 1)]

theorem exists_smooth_curve (p q : sphere (0 : F) 1) :
    ∃ γ : ℝ → sphere (0 : F) 1,ContMDiff 𝓘(ℝ,ℝ) (𝓡 n) ∞ γ ∧ γ 0=p ∧ γ 1=q := by
  let path := PathConnectedSpace.somePath p q
  let H : ContinuousMap.Homotopy (ContinuousMap.const ℝ p) (ContinuousMap.const ℝ q) :=
    { toFun z := path z.1
      continuous_toFun := path.continuous.comp continuous_fst
      map_zero_left := fun _ ↦ path.source
      map_one_left := fun _ ↦ path.target }
  obtain ⟨K,hK,h0,h1⟩ := exists_smooth (n := n) (E := ℝ) (M := ℝ) p contMDiff_const contMDiff_const H
  exact ⟨fun t ↦ K (t,0),hK.comp (contMDiff_id.prodMk contMDiff_const),h0 0,h1 0⟩

end ANNS.SphereSmoothHomotopy

namespace ANNS.SpherePointCurrents

abbrev Ambient := EuclideanSpace ℝ (Fin 3)
abbrev Model := EuclideanSpace ℝ (Fin 2)
abbrev Sphere := sphere (0 : Ambient) 1

instance dimension : Fact (Module.finrank ℝ Ambient=2+1) := ⟨by simp [Ambient]⟩

theorem sphere_equation (x : Ambient) :
    x ∈ sphere (0 : Ambient) 1 ↔ (x 0)^2+(x 1)^2+(x 2)^2=1 := by
  have hn : ‖x‖^2=(x 0)^2+(x 1)^2+(x 2)^2 := by
    simpa only [Fin.sum_univ_three] using EuclideanSpace.real_norm_sq_eq x
  rw [mem_sphere_zero_iff_norm]
  constructor
  · intro h
    nlinarith
  · intro h
    have hp := norm_nonneg x
    nlinarith

instance pathConnected : PathConnectedSpace Sphere := by
  apply isPathConnected_iff_pathConnectedSpace.mp
  apply isPathConnected_sphere
  · rw [← Module.finrank_eq_rank]
    norm_num [Ambient]
  · norm_num

theorem exists_smooth_curve (p q : Sphere) :
    ∃ γ : ℝ → Sphere,ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,Model) ∞ γ ∧ γ 0=p ∧ γ 1=q :=
  SphereSmoothHomotopy.exists_smooth_curve p q

end ANNS.SpherePointCurrents
