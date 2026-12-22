module

public import ANNSUedaBridge.AbelAsymptotic

/-! # ANNS III.3.16. Simultaneous limiting directions on the k petals. -/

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

namespace Fatou
variable {f E : ℂ → ℂ} {x y z w : ℂ} {R C p : ℝ} {n m k : ℕ} {ε : ℕ → ℝ}

variable {N : ℕ} {r : ℝ}

variable {a d e : ℂ} {F : ℂ → ℂ}
open Parabolic

theorem ray_limits (p : Parabolic F k a) : ∀ᶠ R in atTop, ∀ d ∈ directions k a,
    ∀ w ∈ branch k d '' Half R,
      Tendsto (fun n : ℕ => ((n:ℝ) ^ (k:ℝ)⁻¹) • F^[n] w) atTop (𝓝 d) := by
  obtain ⟨E,hE,h0,t⟩ := p.translation
  apply (eventually_all_finite (directions k a).finite_toSet).mpr
  intro d hd
  obtain ⟨R,v⟩ := lifted p ((mem_directions p.positive).mp hd) hE h0 t
  filter_upwards [eventually_ge_atTop R] with r hr
  exact fun _ hw => lifted_asymptotic (v.shrink hr) hE h0 p.positive hw

theorem petals_and_limits (p : Parabolic F k a) {U : Set ℂ} (h : U ∈ 𝓝 (0:ℂ)) :
    ∃ R : ℝ, Flower F k a U R ∧ ∀ d ∈ directions k a, ∀ w ∈ branch k d '' Half R,
      Tendsto (fun n : ℕ => ((n:ℝ) ^ (k:ℝ)⁻¹) • F^[n] w) atTop (𝓝 d) :=
  ((flowers p h).and (ray_limits p)).exists

end Fatou
end
end ANNS.ChapterIII.Dynamics
