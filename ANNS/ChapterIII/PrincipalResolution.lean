module

public import ANNS.ChapterIII.ProjectedGradient
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.Category.TopCat.Basic

/-! # ANNS III.2.57. Compact-fibre descent from the local principal case of III.2.71 -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.Gradient

open ComplexTangent Filter Set
open scoped Topology NNReal Classical

variable {n m k : ℕ}

open TopologicalSpace

variable {F : H n → ℂ} {a : H n}

/-- The part of a principal log resolution used here, at a single point.
Only the fibre over a needs the normal form. -/
def ResolvedAt (F : H n → ℂ) (a : H n) : Prop :=
  ∃ U : Opens (H n), a ∈ U ∧ ∃ (X : TopCat.{0}) (π : X → U), IsProperMap π ∧
    (∀ y : U, F y.val ≠ 0 → ∃ x, π x = y) ∧
    ∀ x, (π x).val = a → NormalChart (fun p ↦ (π p).val) F x

/-- Local principal specialization of ANNS III.2.71, [BM1, Remark 1.8 and
Theorem 1.10]. This hypothesis contains no derivative bounds. -/
def PrincipalResolution (n : ℕ) : Prop :=
  ∀ (F : H n → ℂ) (a : H n), AnalyticAt ℂ F a → F a = 0 →
    ¬ (∀ᶠ x in 𝓝 a, F x = 0) → ResolvedAt F a

theorem descend (hf : AnalyticAt ℂ F a) (hz : F a = 0) (h : ResolvedAt F a) :
    Estimate (𝓝 a) (fun y ↦ ‖F y‖) (fun y ↦ ‖fderiv ℂ F y‖) := by
  obtain ⟨U,ha,X,π,hπ,ho,hr⟩ := h
  let ρ : X → H n := fun x ↦ (π x).val
  let b : U := ⟨a,ha⟩
  have hc : IsCompact (π ⁻¹' {b}) := hπ.isCompact_preimage isCompact_singleton
  have hρ : Continuous ρ := continuous_subtypeVal.comp hπ.continuous
  have he {x : X} (hx : x ∈ π ⁻¹' {b}) : ρ x = a :=
    congrArg Subtype.val (show π x = b from hx)
  have hl : ∀ x ∈ π ⁻¹' {b}, ∀ᶠ y in 𝓝 x, ‖F (ρ y)‖ ≤ 1 := by
    intro x hx
    have ht : Tendsto ρ (𝓝 x) (𝓝 a) := he hx ▸ hρ.continuousAt
    exact (ht.eventually (hf.continuousAt.norm.eventually
      (Iio_mem_nhds (show ‖F a‖ < 1 by simp [hz])))).mono fun _ h ↦ le_of_lt h
  obtain ⟨θ,hθ,C,hc',V,hv,hs,hb⟩ := compact_control
    (v := fun y ↦ ‖F (ρ y)‖) (g := fun y ↦ ‖fderiv ℂ F (ρ y)‖)
    (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) hc
    (fun x hx ↦ projected hf hz (he hx) (hr x (he hx))) hl
  let W := (π '' Vᶜ)ᶜ
  have hw : IsOpen W := (hπ.isClosedMap _ hv.isClosed_compl).isOpen_compl
  have hm : b ∈ W := by
    rintro ⟨x,hx,hxb⟩
    exact hx (hs hxb)
  refine ⟨θ,hθ,C,hc',?_⟩
  filter_upwards [(U.isOpen.isOpenMap_subtypeVal W hw).mem_nhds
    (show a ∈ (Subtype.val : U → H n) '' W from ⟨b,hm,rfl⟩)]
  rintro _ ⟨y,hy,rfl⟩
  by_cases hfy : F y.val = 0
  · rw [hfy,norm_zero,Real.zero_rpow hθ.1.ne']
    positivity
  obtain ⟨x,rfl⟩ := ho y hfy
  exact (hb x (Classical.byContradiction fun hn ↦ hy ⟨x,hn,rfl⟩)).2

theorem holomorphic (res : PrincipalResolution n) (hf : AnalyticAt ℂ F a) (hz : F a = 0) :
    Estimate (𝓝 a) (fun y ↦ ‖F y‖) (fun y ↦ ‖fderiv ℂ F y‖) := by
  by_cases h : ∀ᶠ x in 𝓝 a, F x = 0
  · refine ⟨1/2,⟨by norm_num,by norm_num⟩,1,one_pos,?_⟩
    filter_upwards [h] with x hx
    rw [hx,norm_zero,Real.zero_rpow (by norm_num : (1/2 : ℝ) ≠ 0)]
    positivity
  exact descend hf hz (res F a hf hz h)

end ANNS.ChapterIII.Gradient
