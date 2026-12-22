module

public import ANNS.ChapterIII.CurveTorusIdentification
public import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete

/-! # ANNS III.2, p. 515. A discrete group of periods on a real line is cyclic. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

open Atlas Bundle HolBundle Matrix
open scoped Bundle CousinData.Vector

namespace TranslationCurve

open HolBundle.Presentation


open Function
open Metric
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5200
variable {p : ℂ → X} {z w : ℂ} {A : Atlas X}

open ANNS ANNS.ChapterIII.FiberExpansion ANNS.ChapterIII.FiberExpansion.Elliptic

namespace PlaneCover

variable {q : ℂ → Y} {B : Atlas Y} {u v : ℂ}

open Submodule

theorem one_direction (L : AddSubgroup ℂ) (hw : w ∈ L) (hne : w ≠ 0)
    (h : span ℝ (L : Set ℂ) ≠ ⊤) (hz : z ∈ L) : ∃ a : ℝ,a • w = z := by
  have hs : ℝ ∙ w ≤ span ℝ (L : Set ℂ) :=
    Submodule.span_le.mpr (singleton_subset_iff.mpr (subset_span hw))
  have hl := finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr h)
  rw [finrank_top,Complex.finrank_real_complex] at hl
  have hm := Submodule.finrank_mono hs
  rw [finrank_span_singleton hne] at hm
  have he := eq_of_le_of_finrank_eq hs (by rw [finrank_span_singleton hne]; omega)
  exact mem_span_singleton.mp (he.symm ▸ subset_span hz : z ∈ ℝ ∙ w)

theorem cyclic (L : AddSubgroup ℂ) [DiscreteTopology L]
    (hw : w ∈ L) (hne : w ≠ 0) (h : span ℝ (L : Set ℂ) ≠ ⊤) :
    ∃ u : ℂ,u ≠ 0 ∧ AddSubgroup.zmultiples u = L := by
  let f := (LinearMap.toSpanSingleton ℝ ℂ w).toAddMonoidHom
  have hi : Injective f := smul_left_injective ℝ hne
  let D := L.comap f
  let g : D → L := fun t => ⟨f t.val,t.property⟩
  have hc : Continuous g :=
    ((LinearMap.toSpanSingleton ℝ ℂ w).continuous_of_finiteDimensional.comp
      continuous_subtypeVal).subtype_mk _
  have hd : DiscreteTopology D := by
    apply discreteTopology_iff_isOpen_singleton_zero.mpr
    have hg : ({0} : Set D) = g ⁻¹' {0} := by
      ext x
      exact ⟨fun e => by rw [show x = 0 from e]; exact Subtype.ext (map_zero f),
        fun e => Subtype.ext (hi (show f x.val = f 0 from
          (congrArg Subtype.val (show g x = 0 from e)).trans (map_zero f).symm))⟩
    rw [hg]
    exact (isOpen_discrete _).preimage hc
  obtain ⟨a,ha⟩ := (D.isAddCyclic_iff_exists_zmultiples_eq).mp
    (AddSubgroup.isAddCyclic_iff_discreteTopology.mpr hd)
  have he : AddSubgroup.zmultiples (f a) = L := by
    ext z
    rw [AddSubgroup.mem_zmultiples_iff]
    constructor
    · rintro ⟨i,rfl⟩
      have : a ∈ D := ha ▸ AddSubgroup.mem_zmultiples _
      exact L.zsmul_mem this i
    intro hz
    obtain ⟨b,hb⟩ := one_direction L hw hne h hz
    have hb' : b ∈ D := show f b ∈ L from mem_of_eq_of_mem hb hz
    rw [← ha,AddSubgroup.mem_zmultiples_iff] at hb'
    obtain ⟨i,rfl⟩ := hb'
    exact ⟨i,(map_zsmul f i a).symm.trans hb⟩
  refine ⟨f a,fun e => hne ?_,he⟩
  rw [← he,e,AddSubgroup.mem_zmultiples_iff] at hw
  obtain ⟨i,hi'⟩ := hw
  exact hi'.symm.trans (smul_zero i)

end PlaneCover

end TranslationCurve

end ANNS.ChapterIII.ComplexGeometry
