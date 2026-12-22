module

public import ANNS.ChapterIII.CurveDeckTranslation
public import ANNS.ChapterIII.FiberEllipticCurve

/-! # ANNS III.2.178. The quotient by the group of periods is the given curve -/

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

theorem descend_quotients {q : ℂ → Y} (hp : Topology.IsQuotientMap p)
    (hq : Topology.IsQuotientMap q) (h : ∀ z w,p z = p w ↔ q z = q w) :
    ∃ e : X ≃ₜ Y, ∀ z,e (p z) = q z := by
  obtain ⟨s,hs⟩ := hp.surjective.hasRightInverse
  obtain ⟨t,ht⟩ := hq.surjective.hasRightInverse
  have hf : (q ∘ s) ∘ p = q := funext fun z => (h _ _).mp (hs _)
  have hg : (p ∘ t) ∘ q = p := funext fun z => (h _ _).mpr (ht _)
  exact ⟨⟨⟨q ∘ s,p ∘ t,fun x => (congrFun hg (s x)).trans (hs x),
    fun y => (congrFun hf (t y)).trans (ht y)⟩,
    hp.continuous_iff.mpr (hf.symm ▸ hq.continuous),
    hq.continuous_iff.mpr (hg.symm ▸ hp.continuous)⟩,congrFun hf⟩

namespace PeriodicCover

variable (h : PeriodicCover p)

abbrev lattice := h.periods.toIntSubmodule

theorem quotient_homeo :
    ∃ e : (ℂ ⧸ h.periods) ≃ₜ X,∀ z : ℂ,e (QuotientAddGroup.mk z) = p z := by
  apply descend_quotients _ h.quotient
  · intro z w
    rw [QuotientAddGroup.eq,h.fiber,add_comm]
  · exact QuotientAddGroup.isQuotientMap_mk _

end PeriodicCover

end TranslationCurve

end ANNS.ChapterIII.ComplexGeometry
