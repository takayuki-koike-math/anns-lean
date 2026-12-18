module

public import ANNS.ChapterIII.ReductionChart
public import ANNS.ChapterIII.ReductionFunctor

/-! # ANNS III.2.52. Atlas of reduced functions on the original space and analytic subsets -/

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

namespace ThickModel

open Reduction Oka Oka.Stein

theorem atlas (h : IsComplexSpace R) : Oka.Grauert.Atlas (functions h) := by
  let := remark_2_30 h
  apply Oka.Grauert.LocalEmbeddings.atlas
  intro p
  obtain ⟨W,hp,d,j,hj⟩ :=
    ReducedFunctions.embeddings (complex h) (reduced R) ((topology R).symm p)
  obtain ⟨U,rfl⟩ := (nil R).pre_surjective W
  exact ⟨U,hp,d,j ∘ pointHomeo U,Oka.Grauert.Chart.presentation (chart h U) hj⟩

theorem analytic_iff (h : IsComplexSpace R) :
    AnalyticGeometry.AnalyticSubset R A ↔ Oka.Stein.AnalyticSubset (functions h) A := by
  rw [← Reduction.analytic_iff h]
  constructor
  · intro ha p
    obtain ⟨W,hp,d,s,hs⟩ := ha ((topology R).symm p)
    obtain ⟨U,rfl⟩ := (nil R).pre_surjective W
    exact ⟨U,hp,d,s,fun x ↦ hs (point (R := R) x)⟩
  intro ha q
  obtain ⟨U,hq,d,s,hs⟩ := ha (topology R q)
  exact ⟨(nil R).pre U,hq,d,s,fun x ↦ hs ⟨x.val.val,x.property⟩⟩

end ThickModel

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
