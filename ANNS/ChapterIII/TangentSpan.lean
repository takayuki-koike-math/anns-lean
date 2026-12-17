module

public import ANNS.ChapterIII.LeviDdc

/-! # ANNS III.1, pp.344–345. The complexified tangent space and its (1,0) part -/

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

def complexified (ρ : H n → ℝ) (x : H n) : Submodule ℂ (TC n) :=
  Submodule.span ℂ (realIn '' LinearMap.ker (fderiv ℝ ρ x).toLinearMap)

def complexifyD (ρ : H n → ℝ) (x : H n) : TC n →ₗ[ℂ] ℂ where
  toFun w := del ρ x (dz w) + conj (del ρ x (star (dzBar w)))
  map_add' u v := by
    have h : dz (u+v) = dz u + dz v := by simp [dz,smul_add,add_add_add_comm]
    have k : dzBar (u+v) = dzBar u + dzBar v := by simp [dzBar,smul_add,add_sub_add_comm]
    rw [h,k,star_add,map_add,map_add,map_add]
    ring
  map_smul' c u := by
    have h : dz (c • u) = c • dz u := by simp [dz,smul_add,smul_comm I c]
    have k : dzBar (c • u) = c • dzBar u := by simp [dzBar,smul_sub,smul_comm I c]
    rw [h,k,star_smul,map_smul,map_smul,star_def,smul_eq_mul,smul_eq_mul,map_mul,conj_conj,
      RingHom.id_apply,smul_eq_mul,mul_add]

theorem complexifyD_real (hd : DifferentiableAt ℝ ρ x) (v : H n) :
    complexifyD ρ x (realIn v) = (↑(fderiv ℝ ρ x v) : ℂ) := by
  change del ρ x (dz (realIn v)) + conj (del ρ x (star (dzBar (realIn v)))) = _
  rw [dz_realIn,dzBar_realIn]
  change del ρ x v + conj (del ρ x (star (star v))) = _
  rw [star_star,partial_eq hd]
  apply Complex.ext <;> simp [div_eq_mul_inv]
  ring

theorem complexified_le (hd : DifferentiableAt ℝ ρ x) :
    complexified ρ x ≤ LinearMap.ker (complexifyD ρ x) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨v,hv,rfl⟩
  rw [SetLike.mem_coe,LinearMap.mem_ker,complexifyD_real hd,show fderiv ℝ ρ x v = 0 from hv,
    ofReal_zero]

theorem horizontal_iff_lift (hd : DifferentiableAt ℝ ρ x) (u : H n) :
    u ∈ tangent ρ x ↔ lift10 u ∈ complexified ρ x := by
  rw [lift10_eq,J_realIn,formula_102 hd]
  constructor
  · rintro ⟨h,k⟩
    exact (complexified ρ x).sub_mem (Submodule.subset_span ⟨u,h,rfl⟩)
      ((complexified ρ x).smul_mem I (Submodule.subset_span ⟨I • u,k,rfl⟩))
  · intro h
    have he := LinearMap.mem_ker.mp (complexified_le hd h)
    rw [map_sub,map_smul,complexifyD_real hd,complexifyD_real hd,smul_eq_mul] at he
    exact ⟨by simpa using congrArg Complex.re he,by simpa using congrArg Complex.im he⟩

def horizontalMap (ρ : H n → ℝ) (x : H n) : tangent ρ x →ₗ[ℂ] TC n :=
  (T10 n).subtype.comp ((to10 n).toLinearEquiv.toLinearMap.comp (tangent ρ x).subtype)

theorem formula_100 (hd : DifferentiableAt ℝ ρ x) :
    LinearMap.range (horizontalMap ρ x) = complexified ρ x ⊓ T10 n := by
  ext w
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨(horizontal_iff_lift hd _).mp u.property,(to10 n u.val).property⟩
  · rintro ⟨h,h'⟩
    have he : lift10 w.1 = w := Prod.ext rfl (mem_T10.mp h').symm
    exact ⟨⟨w.1,(horizontal_iff_lift hd _).mpr (he.symm ▸ h)⟩,he⟩

end ANNS.ChapterIII.Hypersurface
