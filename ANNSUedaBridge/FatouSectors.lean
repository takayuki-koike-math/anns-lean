module

public import ANNSUedaBridge.FatouRestriction

/-! # ANNS III.3.16. The inverse image of the half-plane and the attracting sectors. -/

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

variable {F G f g : ℂ → ℂ} {a c z w : ℂ} {k q n m : ℕ}

namespace Fatou
variable {R r s : ℝ} {U V : Set ℂ} {φ ψ T Z Φ : ℂ → ℂ}

open Parabolic
variable {d e : ℂ}

variable {E : ℂ → ℂ}

theorem petal_on_ray (p : Parabolic F k a) (hd : d ∈ directions k a)
    (hU : U ∈ 𝓝 (0:ℂ)) :
    ∃ R : ℝ, 0 < R ∧ branch k d '' Half R ⊆ U ∧
      Petal F (branch k d '' Half R) ∧
      ∀ᶠ (t : ℝ) in 𝓝[>] 0, d * (t:ℂ) ∈ branch k d '' Half R := by
  obtain ⟨E,hE,h0,e⟩ := p.translation
  have w := (mem_directions p.positive).mp hd
  obtain ⟨R,hR⟩ := lifted p w hE h0 e
  obtain ⟨s,_,hs⟩ := tail_inside p.positive d hU
  have v := hR.shrink (le_max_left R s)
  exact ⟨_,v.pos,hs _ (le_max_right _ _),v.petal p w,ray_inside p.positive _ _⟩

theorem covering_sectors (hk : 0 < k) (ha : a ≠ 0) (hR : 0 ≤ R) (hw : w ≠ 0) :
    zeta k a w ∈ Half R ↔ ∃ d ∈ directions k a, w ∈ branch k d '' Half R := by
  constructor
  · intro hz
    let z := zeta k a w
    have hn : z ≠ 0 := half_ne hR hz
    let v := Complex.exp (-(k:ℂ)⁻¹ * Complex.log z)
    have hv : v ≠ 0 := Complex.exp_ne_zero _
    have h : v^k = z⁻¹ := by
      have t : (k:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
      unfold v
      rw [← Complex.exp_natCast_mul,← mul_assoc,mul_neg,
        mul_inv_cancel₀ t,neg_one_mul,Complex.exp_neg,Complex.exp_log hn]
    refine ⟨w/v,(mem_directions hk).mpr ?_,z,hz,div_mul_cancel₀ w hv⟩
    rw [div_pow,h,div_inv_eq_mul]
    unfold z zeta
    rw [mul_div_cancel₀ _ (pow_ne_zero k hw)]
  rintro ⟨d,hd,z,hz,rfl⟩
  rwa [branch_left hk ha ((mem_directions hk).mp hd) (half_ne hR hz)]

end Fatou
end
end ANNS.ChapterIII.Dynamics
