module

public import ANNS.ChapterI.GreenePointTest

/-! # The top transverse coefficient of a divergence equation on a coordinate power
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.GreeneWu
open EllipticLocal CoordinatePDE

open ContDiffMapSupportedIn
variable {n : ℕ} {D K : Compacts (Chart n)} {x v : Chart n} {i : Fin n}
    {T : SmoothSupported.Space D →L[ℝ] ℝ}
variable {U : Set (Chart n)} {f : Chart n → ℝ} {P : Divergence n}

namespace Divergence

theorem Good.lower_power (h : P.Good U) (ho : IsOpen U) (hx : x ∈ U)
    (hf : ContDiffOn ℝ ∞ f U) (i : Fin n) (k : ℕ) :
    ∃ F g : Chart n → ℝ,ContDiffOn ℝ ∞ F U ∧ ContDiffOn ℝ ∞ g U ∧
      fderiv ℝ F x = 0 ∧ ∀ y ∈ U,P.weighted F y =
        affine i x y ^ k * f y + affine i x y ^ (k+1) * g y := by
  let z := affine i x
  let c := ((k:ℝ)+2) * ((k:ℝ)+1)
  let w := fun y ↦ c * P.coeff i i y
  have hp (y) (hy : y ∈ U) : 0 < w y :=
    mul_pos (by unfold c; positivity) (mul_pos (h.positive y hy) (h.definite y hy).diag_pos)
  let a := fun y ↦ -f y / w y
  have ha : ContDiffOn ℝ ∞ a U :=
    hf.neg.div (contDiffOn_const.mul (h.coeff i i)) (fun y hy ↦ (hp y hy).ne')
  have hz : ContDiffOn ℝ ∞ z U := (smooth_affine _ _).contDiffOn
  let F := fun y ↦ z y ^ (k+2) * a y
  let g := fun y ↦ P.ρ y * (z y * P.delta a y + ((k:ℝ)+2) * a y * P.delta z y -
    2 * ((k:ℝ)+2) * P.energy z a y)
  have hg : ContDiffOn ℝ ∞ g U :=
    h.density.mul (((hz.mul (h.delta ho ha)).add
      ((contDiffOn_const.mul ha).mul (h.delta ho hz))).sub
        (contDiffOn_const.mul (h.energy ho hz ha)))
  refine ⟨F,g,(hz.pow _).mul ha,hg,?_,?_⟩
  · have h0 : z x = 0 := sub_self _
    have hd := ((hz.pow (k+1)).contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)
    have he := ((hz.mul ha).contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)
    rw [show F = fun y ↦ z y^(k+1) * (z y * a y) from by funext; simp [F,pow_succ,mul_assoc]]
    simpa [h0] using! (hd.hasFDerivAt.mul he.hasFDerivAt).fderiv
  · intro y hy
    have he : a y * (c * (P.ρ y * P.a y i i)) = -f y :=
      div_mul_cancel₀ _ (hp y hy).ne'
    unfold F Divergence.weighted g
    rw [h.delta_mul ho (hz.pow _) ha hy,h.delta_pow ho hz hy,
      P.energy_pow ho hz a hy (k+1),P.energy_affine]
    push_cast
    unfold c at he
    unfold z
    linear_combination -(affine i x y ^ k) * he
end Divergence

end ANNS.GreeneWu
