module

public import ANNS.ChapterIII.SiuCurrentLoci
public import ANNS.ChapterIII.DirectDivisorIntegration

/-! # ANNS III.2.103. Siu decomposition in arbitrary dimension. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2560000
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

/-- The level sets, decomposition, uniqueness, convergence, and residual
codimension in (175), using integration on the regular locus. -/
theorem theorem_2_103_direct (ht : Positive h a C K T) : Result h a C K T :=
  theorem_2_103_terms ht (RegularIntegration.prime_terms h a C K)

/-- In (175) the series is the absolutely summable series of integrals on
the regular loci, with the coefficient of each hypersurface indexed by itself. -/
theorem formula_175_direct (ht : Positive h a C K T) (hs : Represents h a C K T S)
    {D : Decomposition h a C K} (hd : IsDecomposition h a C K T D) (f : FormTest h a C K) :
    HasSum (fun P : Function.support D.1 ↦ (D.1 P.val : ℂ) *
      RegularIntegration.integral h a C K P.val.property.1
        (DivisorCurrent.prime_dimension h a P.val).2 f) (T f - D.2 f) ∧
    Summable (fun P : Component R ↦ ‖(D.1 P : ℂ) *
      RegularIntegration.integral h a C K P.property.1
        (DivisorCurrent.prime_dimension h a P).2 f‖) := by
  have hi := ((theorem_2_103_direct ht).for_potential hs).identify D hd
  have hf := RegularIntegration.prime_terms h a C K
  exact ⟨hi.weak _ hf f,hi.absolute _ hf f⟩

end ANNS.ChapterIII.SiuLevels

