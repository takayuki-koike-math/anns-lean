module

public import ANNS.ChapterIII.PicardPeriodBasis
public import ANNS.ChapterIII.PicardComplexTorus
public import ANNS.ChapterIII.PicardUnitary

/-! # ANNS III.2.138. The compact complex torus of topologically trivial holomorphic line bundles -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Torus

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
attribute [local instance] OrderedCech.has_ext realModule
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5600
open LocalCoordinates Coherence ANNS.ChapterII.SheafModules
open QuotientCoherence (germAt germAt_res)
open Potentials.FlatLines (loc hol inclusion sheafI sheafI_map sheaf_injective)
open HolBundle HolBundle.Presentation HolBundle.Presentation.Hodge
open Bidegree Bidegree.WithFrame
open HolBundle.Presentation.Dolbeault
variable {Y : Type} [TopologicalSpace Y] [T2Space Y] {n : ℕ} {A : Atlas Y}
attribute [local instance] complexOnO realOnO towerOnO
attribute [local instance] realBase
variable [CompactSpace Y] [SecondCountableTopology Y] {b : A.Pure n}
    (g : Fundamental.Metric b) (hg : g.Kahler)


variable (h : IsComplexSpace A.object)
set_option maxHeartbeats 2300000

include g hg in
theorem period_torus : IsTorus (periodGroup A.object) (formula_194 h) (DeRham.number A 0 1) :=
  isTorus _ (canonicalChart g) (periods_lattice g hg _) (formula_194 h)

include g hg in
theorem compact_picard :
    let _ := topology (periodGroup A.object) (formula_194 h)
    CompactSpace (Pic0 h) :=
  IsTorus.compact _ _ (period_torus g hg h)

include g hg in
/-- The equivalence in (194) specifies the quotient charts and the integral periods. -/
theorem proposition_2_138 :
    IsTorus (periodGroup A.object) (formula_194 h) (DeRham.number A 0 1) ∧
    (∃ β : Module.Basis (Fin (2 * DeRham.number A 0 1)) ℝ (Hs (O A.object) 1),
      Submodule.span ℤ (Set.range β) = (periodGroup A.object).toIntSubmodule) ∧
    ∀ L ∈ Pic0 h, ∃! z,sheafI A.object z = L :=
  ⟨period_torus g hg h,actual_basis g hg,unitary_class g hg h⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Torus
