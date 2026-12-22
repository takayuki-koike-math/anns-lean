module

public import ANNS.ChapterIII.SiuCurrentLoci
public import ANNS.ChapterIII.NormalizedSurfaceLelong

/-! # ANNS III.2.103. Siu decomposition on surfaces via curve normalization, including the actual series on tests. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.SiuLevels

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
open Set Filter
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open ComplexGeometry.AnalyticGeometry Atlas.Potential
open AnalyticGeometry.Integration AnalyticGeometry.Siu
open Reduction Modification Resolution Dimension LocRingSpC
open Source ManifoldExteriorDerivative
open _root_.ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.DivisorCurrent (Family Terms)
open _root_.ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Weil (Component)
open scoped ENat Topology Manifold ContDiff Classical ComplexOrder
variable {R : LocRingSpC} {n : ℕ} {c : ℝ}
    {h : IsComplexManifold R} {a : h.chart.atlas.Pure n}
    {C : Centers h a} {K : CompactExhaustion R.space}
    {T : Current h a C K} {S : Global h.chart.atlas}

/-- In complex dimension at most two the normalized prime divisors are
smooth. No desingularization input and no level-set input remain. -/
theorem surface (hn : n ≤ 2) (ht : Positive h a C K T) : Result h a C K T :=
  Siu.theorem_2_103_surface hn (analytic_input h a C K) ht

theorem surface_decomposition (hn : n ≤ 2) (ht : Positive h a C K T) :
    ∃! D, IsDecomposition h a C K T D :=
  (surface hn ht).decomposition

/-- Exhibit a single family of geometric integration currents. The weak
and absolute convergence assertions are specialized to this family, and
the weights are identified for every possible decomposition. -/
theorem surface_series (hn : n ≤ 2) (ht : Positive h a C K T) :
    ∃ F : Family h a C K ((n-1)*2), Terms h a C K F ∧
    ∃ S, Represents h a C K T S ∧ ∃! D : Decomposition h a C K,
      IsDecomposition h a C K T D ∧ Identified h a C K T S D ∧
      ∀ f : FormTest h a C K,
        HasSum (fun P : Function.support D.1 => (D.1 P.val : ℂ) * F.term P.val f)
          (T f - D.2 f) ∧
        Summable (fun P => ‖(D.1 P : ℂ) * F.term P f‖) := by
  obtain ⟨F,hf⟩ := DivisorCurrent.small_family h a C K hn
  obtain ⟨S,⟨hs,hc⟩,_⟩ := surface hn ht
  obtain ⟨D,hd,he⟩ := hc.decomposition
  have hi := hc.identify D hd
  exact ⟨F,hf,S,hs,D,⟨hd,hi,fun f => ⟨hi.weak F hf f,hi.absolute F hf f⟩⟩,
    fun _ h => he _ h.1⟩

end ANNS.ChapterIII.SiuLevels
