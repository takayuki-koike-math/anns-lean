module

public import ANNSUeda.Suspension.FlatJetHol

/-! # ANNS IV.7. Passing the seam advances the input by one iterate. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
namespace ANNS.ChapterIV.Suspension
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4200

open ANNS ANNS.ChapterIII.EllipticVariation
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
namespace Data
variable (S : Data) {z u w : ℂ} {p q r : ℂ × ℂ}
open SmoothCurve
variable {k : ℕ}

namespace FlatJet
variable {S} (L : FlatJet S k) {i j : L.J}

theorem shift_twist (hz : z ∈ S.strip) (ht : S.τ+z ∈ S.strip) (hi : L.patch i z) :
    S.μ * L.twist i (S.τ+z) = L.twist i z := by
  have e := (Higher.across hz ht).self_of_nhds
  rw [show S.f 0 = 0 from S.germ.fixed] at e
  have hp := S.middle hz
  have hq := S.middle ht
  have ha := L.matched.sub i hi
  have hb := S.chart_window ha
  have h := S.factor_mul hp hb ((S.point_eq hp hq).mp e.symm)
    ((S.point_eq hq hb).mp (e.trans (S.point_chart ha).symm))
  rw [S.factor_up (show ((S.τ+z,(0:ℂ))).1.im = z.im + S.τ.im by simp [add_comm])] at h
  unfold twist
  rw [e]
  exact h

theorem shift (r : ℕ) (hz : z ∈ S.strip) (ht : S.τ+z ∈ S.strip) :
    L.coefficient (r+1) z = S.μ * L.coefficient r (S.τ+z) := by
  obtain ⟨i,hi⟩ := L.available hz
  have he := Higher.across hz ht
  have h0 := he.self_of_nhds
  rw [show S.f 0 = 0 from S.germ.fixed] at h0
  have hj : L.patch i (S.τ+z) := by unfold patch; rw [h0];exact hi
  let g := L.coord i (S.τ+z) ∘ (S.f : ℂ → ℂ)^[r]
  have e : L.coord i z ∘ (S.f : ℂ → ℂ)^[r+1] =ᶠ[𝓝 (0:ℂ)] fun w => S.μ * g w := by
    filter_upwards [(S.germ.iterate_tendsto r).eventually he] with w hw
    have hp : S.point (S.τ+z,(S.f : ℂ → ℂ)^[r] w) =
        S.point (z,S.f ((S.f : ℂ → ℂ)^[r] w)) := hw
    simp only [comp_apply,iterate_succ',g,coord,hp,← mul_assoc,L.shift_twist hz ht hi]
  rw [L.coefficient_eq _ hz hi,L.coefficient_eq _ ht hj,(e.iteratedDeriv k).eq_of_nhds]
  exact iteratedDeriv_const_mul S.μ ((L.regular_input r ht hj).of_le (by simp))

theorem jump {q : ℕ} (hz : z ∈ S.strip) {H : ℂ → ℂ}
    (h : Jet.Contact ((S.f : ℂ → ℂ)^[q]) id k H) :
    L.coefficient q z - L.coefficient 0 z = (k.factorial:ℂ) * H 0 := by
  obtain ⟨i,hi⟩ := L.available hz
  rw [L.coefficient_eq _ hz hi,L.coeff_zero hz hi]
  exact Jet.jump (S.germ.iterate_fixed_zero q) (S.germ.iterate_analytic q)
    (L.hol hz hi) (L.first hz hi) h

end FlatJet

end Data

end
end ANNS.ChapterIV.Suspension
