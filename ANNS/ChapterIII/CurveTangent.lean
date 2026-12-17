module

public import ANNS.ChapterIII.HypersurfaceNormal

/-! # ANNS III.1.15 and III.1.17. Empty spectrum and single-point integral leaves -/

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

variable {ρ : H 1 → ℝ} {M : Set (H 1)} {x : H 1}

theorem tangent_one (hr : Defines M 2 ρ x) : tangent ρ x = ⊥ := by
  have hf : ContDiffAt ℝ 2 ρ x := Filter.Eventually.self_of_nhds hr.regularity
  have h := tangent_dim (hf.differentiableAt (by norm_num)) hr.regular
  exact Submodule.finrank_eq_zero.mp (by omega)

theorem remark_1_15_empty (hr : Defines M 2 ρ x) :
    ∀ {m : ℕ} (r : Fin m → ℝ), IsEigenlist ρ x r → m = 0 := by
  intro m r he
  rw [← he.1]
  exact Submodule.finrank_eq_zero.mpr (tangent_one hr)

theorem remark_1_17 (hr : Defines M 2 ρ x) : FlatAt ρ x := by
  intro u hu v _
  rw [tangent_one hr,Submodule.mem_bot] at hu
  subst u
  simp [form,levi,D]

/-- Parametrizations tangent to this distribution are constant on connected
open sets, in every parameter dimension. -/
theorem integral_constant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Set E} {f : E → H 1} (ho : IsOpen V) (hc : IsPreconnected V)
    (hf : DifferentiableOn ℝ f V)
    (hr : ∀ p ∈ V, ∃ ρ, Defines M 2 ρ (f p) ∧ ∀ v, fderiv ℝ f p v ∈ tangent ρ (f p)) :
    ∀ p ∈ V, ∀ q ∈ V, f p = f q := by
  have hd : ∀ p ∈ V, fderiv ℝ f p = 0 := by
    intro p hp
    obtain ⟨ρ,h,hv⟩ := hr p hp
    exact ContinuousLinearMap.ext fun v ↦ by
      simpa [tangent_one h] using hv v
  intro p hp q hq
  exact ho.is_const_of_fderiv_eq_zero hc hf hd hp hq

/-- A connected union of integral charts has singleton image. -/
theorem singleton_leaf {Y : Type*} [TopologicalSpace Y] [PreconnectedSpace Y]
    {f : Y → H 1} (h : ∀ y, ∀ᶠ z in 𝓝 y, f z = f y) (y : Y) :
    Set.range f = {f y} := by
  have hc : IsLocallyConstant f := (IsLocallyConstant.iff_eventually_eq f).mpr h
  refine Set.Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨y,rfl⟩)
  rintro _ ⟨z,rfl⟩
  exact hc.apply_eq_of_preconnectedSpace z y

theorem integral_leaf {Y E : Type*} [TopologicalSpace Y] [PreconnectedSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Y → H 1}
    (charts : ∀ y : Y, ∃ (V : Set E) (g : E → H 1), IsOpen V ∧ IsPreconnected V ∧
      DifferentiableOn ℝ g V ∧
      (∀ p ∈ V, ∃ ρ, Defines M 2 ρ (g p) ∧ ∀ v, fderiv ℝ g p v ∈ tangent ρ (g p)) ∧
      ∀ᶠ z in 𝓝 y, f z ∈ g '' V) (y : Y) :
    Set.range f = {f y} := by
  apply singleton_leaf _ y
  intro p
  obtain ⟨V,g,ho,hc,hf,hr,hg⟩ := charts p
  obtain ⟨q,hq,eq⟩ := hg.self_of_nhds
  filter_upwards [hg] with z hz
  obtain ⟨w,hw,ew⟩ := hz
  exact ew.symm.trans ((integral_constant ho hc hf hr w hw q hq).trans eq)

end ANNS.ChapterIII.Hypersurface
