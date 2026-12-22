module

public import ANNS.ChapterIII.PicardRealLinear
public import ANNS.ChapterIII.PicardIntegralLattice

/-! # ANNS III.2.138. The real map has no kernel on a compact complex manifold -/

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
variable {R : LocRingSpC} {x : R.space} {U : Opens R.space}
attribute [local instance] complexOnO realOnO towerOnO

theorem real_injective [CompactSpace R.space] [Countable (Class R.space.toTopCat ℤ)]
    (h : IsComplexSpace R) : Injective (realLinear R) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  by_contra ne
  have lift (r : ℝ) : ∃ k : Class R.space.toTopCat ℤ,
      onClass _ integral k = r • z := by
    apply (Cech.kernel (r • z)).mp
    apply sheaf_injective h
    rw [map_zero,← real_to_pic h]
    change toPic h (realLinear R (r • z)) = _
    rw [map_smul,hz,smul_zero,map_zero]
  choose k hk using lift
  have hi : Injective k := fun r s he =>
    smul_left_injective ℝ ne ((hk r).symm.trans ((congrArg (onClass _ integral) he).trans (hk s)))
  exact not_countable hi.countable

theorem atlas_injective {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [SecondCountableTopology Y] (A : Atlas Y) :
    Injective (realLinear A.object) := by
  let _ : CompactSpace A.object.space := inferInstanceAs (CompactSpace Y)
  let _ : Countable (Class A.object.space.toTopCat ℤ) := countable_class (X:=TopCat.of Y) A ℤ
  exact real_injective (example_2_31_i A.manifold)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Torus
