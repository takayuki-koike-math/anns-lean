module

public import ANNS.ChapterIII.SliceGenerators

/-! # ANNS Mini-Exercise III.2.8(ii), Appendix p.898. Local extension constant in normal directions -/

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

open Atlas Slice

variable {A : Atlas X} {B : Atlas Y} {S : Set X} {p q : S} {r s : ℕ}

namespace IsSubmanifold

variable (h : IsSubmanifold A S)

theorem extension_iff {f : S → ℂ} : h.atlas.Good f p ↔
    ∃ g : X → ℂ, A.Good g p.val ∧ g ∘ Subtype.val =ᶠ[𝓝 p] f := by
  constructor
  · intro hf
    let a := h.frame p
    let u := (f ∘ a.chart.symm) ∘ first (h.dim p) (h.codim p)
    have hg : AnalyticAt ℂ (f ∘ a.chart.symm) (first (h.dim p) (h.codim p) (a.e p.val)) :=
      (good_iff (h.admits a) a.here).mp hf
    have hu : AnalyticAt ℂ u (a.e p.val) := hg.comp ((first _ _).analyticAt _)
    refine ⟨u ∘ a.e,(good_chart a.admitted a.mem).postcomp hu,?_⟩
    filter_upwards [a.chart.open_source.eventually_mem a.here] with y hy
    exact congrArg f (a.chart.left_inv hy)
  · rintro ⟨g,hg,he⟩
    exact (hg.comp (h.inclusion p)).congr he

abbrev j : TopCat.of S ⟶ TopCat.of X := TopCat.ofHom ⟨Subtype.val,continuous_subtypeVal⟩

abbrev pre (S : Set X) (U : Opens X) := (Opens.map (j (S := S))).obj U

abbrev inclusionMap : h.atlas.object ⟶ A.object := Atlas.morphism h.inclusion

def restriction (U : Opens X) : A.Ring U →+* h.atlas.Ring (pre S U) :=
  (h.inclusionMap.val.c.app (op U)).hom

theorem restriction_apply {U : Opens X} (s : A.Ring U) (x : pre S U) :
    (h.restriction U s).val x = s.val ⟨x.val.val,x.property⟩ :=
  Atlas.pullback h.inclusionMap U s x

theorem kernel_iff {U : Opens X} (s : A.Ring U) :
    s ∈ RingHom.ker (h.restriction U) ↔ s ∈ (A.ideal S).obj (op U) := by
  rw [RingHom.mem_ker,Atlas.mem_ideal]
  constructor
  · intro he x hx
    let y : pre S U := ⟨⟨x.val,hx⟩,x.property⟩
    exact (h.restriction_apply s y).symm.trans (congrArg (fun t ↦ t.val y) he)
  · intro hs
    apply Subtype.ext
    funext y
    exact (h.restriction_apply _ _).trans (hs _ y.val.property)

end IsSubmanifold

end ANNS.ChapterIII.ComplexGeometry
