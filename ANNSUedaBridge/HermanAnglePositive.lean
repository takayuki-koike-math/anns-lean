module

public import ANNSUedaBridge.HermanAngleControl

/-! # ANNS III.3.11. Strict positivity on the real axis, including large periods. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Herman
open Renormalization CircleKAM CircleDeg1Lift Complex
open scoped ComplexConjugate
variable {D A M d s t r u v R c L : ℝ} {V W : CircleDeg1Liftˣ} {F G J K B : ℂ → ℂ}
  {z w x y a b ξ ζ η μ : ℂ} {p q i j n k m : ℕ} {e : ℤ}
theorem combine_terms (h : w ≠ 0) (p : 1-x ≠ 0) (q : 1-y ≠ 0) :
    1/w+(x/(w*(1-x))+y/(w*(1-y))) = (1-x*y)/(w*((1-x)*(1-y))) := by
  field_simp
  ring

theorem Spacious.angle_positive (a : Spacious A d r) (x : ℝ) :
    0 < deriv (fun t : ℝ => (discAngle A d t).re) x := by
  have i := real_mem (by norm_num : (0:ℝ) ≤ 4) x
  have j := a.weight_ne i
  rw [(a.angle_diff i).real_of_complex.deriv,angularTerm,angularTerm,
    combine_terms (ofReal_ne_zero.mpr a.pos.ne') (a.weight_ne (band_neg i)) j,
    weight_neg_mul,weight_conj,
    show 1-conj (discWeight A d x) = conj (1-discWeight A d x) by rw [map_sub,map_one],
    mul_comm (conj _),Complex.mul_conj,← ofReal_mul,← ofReal_pow,← ofReal_one,
    ← ofReal_sub,← ofReal_div,ofReal_re]
  exact div_pos a.mark_square (mul_pos a.pos (by
    rw [Complex.normSq_eq_norm_sq]
    exact pow_pos (norm_pos_iff.mpr j) _))
end Herman
end
end ANNS.ChapterIII.Dynamics
