module

public import ANNSUedaBridge.HermanMirrorUnit

/-! # ANNS III.3.11. The prescribed equation from a single symmetric interpolation. -/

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
open Renormalization Complex
open scoped ComplexConjugate NNReal
variable {A M N r u v : ℝ} {z w a b c d : ℂ} {F G H J U V : ℂ → ℂ} {P : ℂ ≃ₜ ℂ}
theorem jac_unique (h : jac a b = jac c d) : a = c ∧ b = d := by
  have l := DFunLike.congr_fun h 1
  have q := DFunLike.congr_fun h I
  rw [jac_apply,jac_apply,map_one,mul_one,mul_one,mul_one,mul_one] at l
  rw [jac_apply,jac_apply,conj_I,mul_neg,mul_neg,← sub_eq_add_neg,
    ← sub_eq_add_neg,← sub_mul,← sub_mul] at q
  have t := mul_right_cancel₀ I_ne_zero q
  exact ⟨by linear_combination (1/2:ℂ)*l + (1/2:ℂ)*t,
    by linear_combination (1/2:ℂ)*l - (1/2:ℂ)*t⟩

def LocalRatio (r : ℝ) (F G J : ℂ → ℂ) (z : ℂ) :=
  ∃ a b, HasFDerivAt J (jac a b) z ∧ a*F (compress r z) = b*(1 + G (compress r z))

theorem local_reflect (h : ∀ z, J (conj z) = conj (J z)) (p : LocalRatio r F G J z)
    (t : LocalRatio r F G J (conj z)) : CanStraighten r F G J z := by
  obtain ⟨a,b,j,u⟩ := p
  obtain ⟨c,d,k,v⟩ := t
  have s : imageConj J = J := funext fun w => by simp [imageConj,h]
  have m := imageConj_diff (z:=z) k
  rw [s] at m
  obtain ⟨l,o⟩ := jac_unique (j.unique m)
  refine ⟨a,b,j,u,?_⟩
  rw [l,o,starRingEnd_self_apply,starRingEnd_self_apply,← compress_conj]
  exact v
end Herman
end
end ANNS.ChapterIII.Dynamics
