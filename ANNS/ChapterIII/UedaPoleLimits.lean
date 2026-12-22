module

public import ANNS.ChapterIII.UedaLeviLimits
public import ANNS.ChapterIII.UedaCompactPhase

/-! # ANNS V.4.6. Asymptotic hypotheses on a pole and convergence of the entries -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2150000
set_option synthInstance.maxHeartbeats 220000

open scoped Classical
namespace ANNS.ChapterIII.UedaLevi

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7600
open Filter Set Wirtinger Levi
open scoped Topology ContDiff ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : E → ℂ} {x : E} {s χ : E → ℝ} {t ε : ℝ}
variable {l p : Filter E} {N : E → E} {T : E} {a b θ : ℂ}

/-- Normal and tangential derivatives of a polar function. The normal
is rescaled, while the tangential vector is fixed. -/
structure PoleLimits (l : Filter E) (x : E) (f : E → ℂ) (N : E → E) (T : E) (a b : ℂ) : Prop where
  near : l ≤ 𝓝 x
  smooth : ∀ᶠ y in l, ContDiffAt ℝ 2 f y
  nonzero : ∀ᶠ y in l, f y ≠ 0
  inverse : Tendsto (fun y => (f y)⁻¹) l (𝓝 0)
  normal : Tendsto N l (𝓝 0)
  span : ∀ᶠ y in l, ∀ w : E, ∃ r q : ℂ, w = r • N y + q • T
  dn : Tendsto (fun y => D f y (N y)) l (𝓝 (-1))
  bn : Tendsto (fun y => D (co f) y (N y)) l (𝓝 0)
  dt : Tendsto (fun y => D f y T) l (𝓝 a)
  bt : Tendsto (fun y => D (co f) y T) l (𝓝 b)
  nn : Tendsto (fun y => levi f y (N y) (N y) * conj (f y)) l (𝓝 0)
  nt : Tendsto (fun y => levi f y (N y) T * conj (f y)) l (𝓝 0)
  tn : Tendsto (fun y => levi f y T (N y) * conj (f y)) l (𝓝 0)
  tt : Tendsto (fun y => levi f y T T * conj (f y)) l (𝓝 0)

namespace PoleLimits

theorem along (h : PoleLimits l x f N T a b) (hc : ContDiffAt ℝ 2 χ x) (t ε : ℝ)
    (hp : p ≤ l) (hw : Tendsto (fun y => phase (f y)) p (𝓝 θ))
    {u v : E → E} {u₀ v₀ : E} (hu : Tendsto u l (𝓝 u₀)) (hv : Tendsto v l (𝓝 v₀))
    {r s c d : ℂ}
    (hu₁ : Tendsto (fun y => D f y (u y)) l (𝓝 r))
    (hu₂ : Tendsto (fun y => D (co f) y (u y)) l (𝓝 s))
    (hv₁ : Tendsto (fun y => D f y (v y)) l (𝓝 c))
    (hv₂ : Tendsto (fun y => D (co f) y (v y)) l (𝓝 d))
    (huv : Tendsto (fun y => levi f y (u y) (v y) * conj (f y)) l (𝓝 0))
    (hvu : Tendsto (fun y => levi f y (v y) (u y) * conj (f y)) l (𝓝 0)) :
    Tendsto (fun y => entry (modulus f) χ t ε y (u y) (v y)) p
      (𝓝 ((t:ℂ) * principalForm t θ r s c d + (ε:ℂ) * levi (rc χ) x u₀ v₀)) := by
  have hr := rc_smooth hc
  exact entry_limit_rule (f := f) (χ := χ) (y := id) (u := u) (v := v) t ε
    (h.smooth.filter_mono hp) (h.nonzero.filter_mono hp) (h.inverse.mono_left hp) hw
    (hu₁.mono_left hp) (hu₂.mono_left hp) (hv₁.mono_left hp) (hv₂.mono_left hp)
    (huv.mono_left hp) (hvu.mono_left hp)
    (hr.continuousAt.tendsto.mono_left (hp.trans h.near))
    ((d_limit hr h.near hu).mono_left hp) ((db_limit hr h.near hv).mono_left hp)
    ((levi_limit hr h.near hu hv).mono_left hp)

theorem leading (h : PoleLimits l x f N T a b) (hc : ContDiffAt ℝ 2 χ x) (t ε : ℝ)
    (hp : p ≤ l) (hw : Tendsto (fun y => phase (f y)) p (𝓝 θ)) :
    Tendsto (fun y => entry (modulus f) χ t ε y (N y) (N y)) p
      (𝓝 (leadingNormal t θ)) ∧
    Tendsto (fun y => entry (modulus f) χ t ε y (N y) T) p
      (𝓝 (leadingCross t θ a b)) ∧
    Tendsto (fun y => entry (modulus f) χ t ε y T T) p
      (𝓝 (leadingTangent t ε θ a b (levi (rc χ) x T T))) := by
  have ht : Tendsto (fun _ : E => T) l (𝓝 T) := tendsto_const_nhds
  refine ⟨?_,?_,h.along hc t ε hp hw ht ht h.dt h.bt h.dt h.bt h.tt h.tt⟩
  · simpa only [levi_zero_left,mul_zero,add_zero,leadingNormal] using
      h.along hc t ε hp hw h.normal h.normal h.dn h.bn h.dn h.bn h.nn h.nn
  · simpa only [levi_zero_left,mul_zero,add_zero,leadingCross] using
      h.along hc t ε hp hw h.normal ht h.dn h.bn h.dt h.bt h.nt h.tn

end PoleLimits

end ANNS.ChapterIII.UedaLevi
