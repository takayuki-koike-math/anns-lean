module

public import ANNS.ChapterIII.CurveTranslationQuotient

/-! # ANNS III.2.178. Compactness forces the period group to be a full real lattice -/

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

namespace PeriodicCover

variable (h : PeriodicCover p)

include h in
theorem compact_range [CompactSpace X] {f : ℂ → ℝ}
    (hf : Continuous f) (hper : ∀ z w,p z = p w → f z = f w) :
    IsCompact (range f) := by
  obtain ⟨s,hs⟩ := h.quotient.surjective.hasRightInverse
  have he : (f ∘ s) ∘ p = f := funext (fun z => hper _ _ (hs _))
  have hc : Continuous (f ∘ s) := h.quotient.continuous_iff.mpr (he.symm ▸ hf)
  rw [← he,range_comp,h.quotient.surjective.range_eq,image_univ]
  exact isCompact_range hc

theorem isLattice [CompactSpace X] :
    let _ : DiscreteTopology h.lattice := h.discrete
    IsZLattice ℝ h.lattice := by
  let _ : DiscreteTopology h.lattice := h.discrete
  refine ⟨?_⟩
  let V := Submodule.span ℝ (h.lattice : Set ℂ)
  apply top_unique
  intro a _
  by_contra ha
  obtain ⟨f,hf,hk⟩ := Submodule.exists_dual_map_eq_bot_of_notMem (show a ∉ V from ha) inferInstance
  have hc : IsCompact (range f) := by
    apply h.compact_range f.continuous_of_finiteDimensional
    intro z w he
    have hw : w + -z ∈ V := Submodule.subset_span ((h.fiber).mp he)
    have hm : f (w + -z) ∈ V.map f := Submodule.mem_map_of_mem hw
    rw [hk,Submodule.mem_bot,map_add,map_neg,← sub_eq_add_neg,sub_eq_zero] at hm
    exact hm.symm
  have hs : Surjective f := fun t => ⟨(t / f a) • a,by
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hf]⟩
  rw [hs.range_eq] at hc
  exact not_bddAbove_univ hc.bddAbove

end PeriodicCover

end TranslationCurve

end ANNS.ChapterIII.ComplexGeometry
