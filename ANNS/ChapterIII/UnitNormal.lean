module

public import ANNS.ChapterIII.PrescribedFrame

/-! # ANNS III.1.14. Unitary normal and the positive stretch along the last coordinate -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 570000

namespace ANNS.ChapterIII.Hypersurface

open Complex
open scoped ComplexConjugate Classical

open Matrix ComplexTangent
open scoped Matrix ComplexOrder

open OneOne Wirtinger Asymptotics Filter Set Metric
open scoped Topology ContDiff

open Levi Defining

variable {n : ℕ} {ρ σ a : H n → ℝ} {M : Set (H n)} {x : H n}

variable {m : ℕ} {T : Submodule ℂ (H n)}

open scoped InnerProductSpace

theorem unit_orthogonal (hd : Module.finrank ℂ T + 1 = n) :
    ∃ a : EuclideanSpace ℂ (Fin n), ‖a‖ = 1 ∧ a ∈ (euclidSub T)ᗮ := by
  have hf : Module.finrank ℂ (euclidSub T)ᗮ = 1 := by
    have h := (euclidSub T).finrank_add_finrank_orthogonal
    rw [euclidSub_finrank,finrank_euclideanSpace,Fintype.card_fin] at h
    omega
  let b := (stdOrthonormalBasis ℂ (euclidSub T)ᗮ).reindex (finCongr hf)
  exact ⟨(b 0).val,b.orthonormal.1 0,(b 0).property⟩

def UnitNormal (T : Submodule ℂ (H n)) (v : H n) : Prop :=
  star v ⬝ᵥ v = 1 ∧ ∀ u ∈ T, star u ⬝ᵥ v = 0

theorem unit_normal (hd : Module.finrank ℂ (tangent ρ x) + 1 = n) :
    ∃ v : H n, ∃ τ : ℝ, 0 < τ ∧ UnitNormal (tangent ρ x) v ∧
      (τ : ℂ) * del ρ x v = I/2 := by
  obtain ⟨a,ha,hm⟩ := unit_orthogonal hd
  have hz : del ρ x a.ofLp ≠ 0 := by
    intro e
    have h := (Submodule.mem_orthogonal _ _).mp hm a (euclidSub_mem.mpr e)
    rw [inner_self_eq_zero] at h
    exact one_ne_zero (ha.symm.trans (by rw [h,norm_zero]))
  let d := del ρ x a.ofLp
  let s := ‖d‖
  have hs : 0 < s := norm_pos_iff.mpr hz
  let c := I * s / d
  have hc : ‖c‖ = 1 := by
    rw [show c = I * s / d from rfl,norm_div,norm_mul,norm_I,one_mul,
      norm_real,Real.norm_of_nonneg hs.le]
    exact div_self hs.ne'
  let b := c • a
  have hb : ‖b‖ = 1 := by simp only [b,norm_smul,ha,hc,mul_one]
  have hbm : b ∈ (euclidSub (tangent ρ x))ᗮ := Submodule.smul_mem _ c hm
  refine ⟨b.ofLp,(2*s)⁻¹,by positivity,⟨?_,?_⟩,?_⟩
  · rw [dotProduct_comm,← EuclideanSpace.inner_eq_star_dotProduct,inner_self_eq_norm_sq_to_K,hb]
    norm_num
  · intro u hu
    rw [dotProduct_comm]
    exact (EuclideanSpace.inner_eq_star_dotProduct ((coords n).symm u) b).symm.trans
      ((Submodule.mem_orthogonal _ _).mp hbm _ (euclidSub_mem.mpr hu))
  · change ((↑((2*s)⁻¹:ℝ)):ℂ) * del ρ x (c • a.ofLp) = _
    rw [map_smul,smul_eq_mul,ofReal_inv,ofReal_mul,ofReal_ofNat]
    change (2 * (s:ℂ))⁻¹ * ((I * s / d) * d) = _
    have hs' : (s:ℂ) ≠ 0 := ofReal_ne_zero.mpr hs.ne'
    have hd' : d ≠ 0 := hz
    field_simp

end ANNS.ChapterIII.Hypersurface
