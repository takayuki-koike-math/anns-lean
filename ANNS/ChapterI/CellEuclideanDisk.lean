module

public import ANNS.ChapterI.CellDisk

/-! # The cone is a genuine closed Euclidean two-disc attached on its boundary
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open Set Function Topology unitInterval
open scoped Classical

namespace ANNS.AlgebraicTopology.Cell


variable {X : Type*} [TopologicalSpace X]

open Cylinder Cylinder.Space Metric

abbrev Disk := closedBall (0 : ℂ) 1

def rim (a : Circle) : Disk := ⟨a,by simp⟩

def polar : C(Circle × I,Disk) where
  toFun p := ⟨(1 - (p.2 : ℝ)) • (p.1 : ℂ),by
    rw [mem_closedBall,dist_zero_right,norm_smul,Circle.norm_coe,mul_one,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr p.2.property.2)]
    linarith [p.2.property.1]⟩
  continuous_toFun := by fun_prop

theorem polar_zero (a : Circle) : polar (a,0) = rim a := by
  apply Subtype.ext
  simp [polar,rim]

theorem polar_norm (a : Circle) (t : I) : ‖(polar (a,t) : ℂ)‖ = 1 - t := by
  change ‖(1 - (t : ℝ)) • (a : ℂ)‖ = _
  rw [norm_smul,Circle.norm_coe,mul_one,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr t.property.2)]

theorem polar_quotient : IsQuotientMap polar := by
  apply polar.continuous.isClosedMap.isQuotientMap polar.continuous
  rintro ⟨z,hz⟩
  rw [mem_closedBall,dist_zero_right] at hz
  by_cases h : z = 0
  · subst z
    exact ⟨(1,1),Subtype.ext (by simp [polar])⟩
  let a : Circle := ⟨‖z‖⁻¹ • z,by
    change ‖z‖⁻¹ • z ∈ sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩
  refine ⟨(a,⟨1 - ‖z‖,sub_nonneg.mpr hz,sub_le_self _ (norm_nonneg _)⟩),Subtype.ext ?_⟩
  change (1 - (1 - ‖z‖)) • (‖z‖⁻¹ • z) = z
  rw [sub_sub_cancel,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr h),one_smul]

variable {o : X} (p : Path o o)

theorem polar_descends : FactorsThrough (bar (attaching p) apex) polar := by
  rintro ⟨a,t⟩ ⟨b,u⟩ he
  have e := congrArg (fun z : Disk ↦ ‖(z : ℂ)‖) he
  change ‖(polar (a,t) : ℂ)‖ = ‖(polar (b,u) : ℂ)‖ at e
  rw [polar_norm,polar_norm] at e
  obtain rfl : t = u := Subtype.ext (by linarith)
  by_cases h : t = 1
  · subst t; simp [bar,apex]
  have H : 1 - (t : ℝ) ≠ 0 := sub_ne_zero.mpr (fun e ↦ h (Subtype.ext e.symm))
  have E : (1 - (t : ℝ)) • (a : ℂ) = (1 - (t : ℝ)) • (b : ℂ) :=
    congrArg Subtype.val he
  obtain rfl : a = b := Subtype.ext (smul_right_injective ℂ H E)
  rfl

def discMap : C(Disk,Filled p) :=
  polar_quotient.lift ⟨bar _ _,continuous_bar⟩ (polar_descends p)

theorem discMap_polar (z : Circle × I) :
    discMap p (polar z) = bar (attaching p) apex z :=
  DFunLike.congr_fun (polar_quotient.lift_comp ⟨bar _ _,continuous_bar⟩ (polar_descends p)) z

theorem discMap_rim (a : Circle) : discMap p (rim a) = base (attaching p a) := by
  rw [← polar_zero,discMap_polar,bar,ray_zero]

def joint (p : Path o o) : X ⊕ Disk → Filled p := Sum.elim base (discMap p)

theorem joint_quotient : IsQuotientMap (joint p) := by
  have hc : Continuous (joint p) :=
    continuous_sum_dom.mpr ⟨continuous_base,(discMap p).continuous⟩
  have hh (a : Circle) (t : I) : joint p (.inr (polar (a,t))) = ray (attaching p) apex a t :=
    discMap_polar p (a,t)
  refine ⟨isCoinducing_iff.mpr ?_,?_⟩
  swap
  · intro z
    cases z with
    | base x => exact ⟨.inl x,rfl⟩
    | band a t h k => exact ⟨_,(hh a t).trans (ray_band _ _ h k)⟩
    | tip d =>
      cases d
      exact ⟨_,(hh 1 1).trans (ray_one _)⟩
  intro S
  symm
  refine ⟨fun h ↦ h.preimage hc,fun h ↦ op.mpr ⟨⟨h.preimage continuous_inl,?_⟩,?_⟩⟩
  · exact isOpen_discrete _
  · have H := h.preimage (continuous_inr.comp polar.continuous)
    have E : joint p ∘ Sum.inr ∘ polar = bar (attaching p) apex := funext (discMap_polar p)
    rw [← E];exact H

end ANNS.AlgebraicTopology.Cell
