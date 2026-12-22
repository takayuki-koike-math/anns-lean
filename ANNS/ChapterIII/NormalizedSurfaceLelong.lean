module

public import ANNS.ChapterIII.NormalizedSurfaceCurrents
public import ANNS.ChapterIII.LelongPoincareManifold
public import ANNS.ChapterIII.SiuViaLocalPotentials

/-! # ANNS III.2.99 and 103. Removing the resolution input on surfaces -/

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
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Integration

open Reduction Modification Resolution Dimension LocRingSpC
attribute [local instance] OpenLift.incl_open
open scoped ENat

variable {p q : ℕ} {S : LocRingSpC} {π : T ⟶ R}

open Source
open scoped ComplexOrder

variable (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (C : Centers h a) (K : CompactExhaustion R.space)



namespace Lelong

theorem theorem_2_99_surface (hn : n ≤ 2) (f : Sections R.space ⊤) (hf : Regular f) :
    ∃! T₀, Formula h a C K f hf T₀ := by
  simp only [formula_iff]
  exact DivisorCurrent.remark_2_98_surface h a C K hn _

end Lelong
end Integration

namespace Siu

variable {h : IsComplexManifold R} {a : h.chart.atlas.Pure n}
    {C : Integration.Source.Centers h a} {K : CompactExhaustion R.space}
    {T₀ : Current h a C K}

/-- The only remaining input here is the analyticity of the rational level sets. -/
theorem theorem_2_103_surface (hn : n ≤ 2)
    (hi : AnalyticInput h a C K) (ht : Positive h a C K T₀) :
    Result h a C K T₀ := by
  obtain ⟨_,hf⟩ := Integration.DivisorCurrent.small_family h a C K hn
  exact with_given_terms hi ht hf

end Siu
end AnalyticGeometry
end ANNS.ChapterIII.ComplexGeometry
