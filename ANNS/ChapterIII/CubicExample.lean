module

public import ANNS.ChapterIII.CubicRegular
public import ANNS.ChapterIII.CubicFinite

/-! # ANNS III.2.47. The nodal rational cubic -/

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

open ANNS.Projective Atlas ProjectiveAtlas
open scoped LinearAlgebra.Projectivization

namespace NodalCubic

open AnalyticGeometry AnalyticGeometry.Branches

theorem parametrization :
    Ramification.FiniteMap mapToCurve ∧ Function.Surjective mapToCurve.val.base ∧
    (∀ p : P 1, J.j (mapToCurve.val.base p) = nu p) ∧
    mapToCurve.val.base ⁻¹' {origin} = {param 1,param (-1)} ∧ param 1 ≠ param (-1) ∧
    (∀ q : J.base, q ≠ origin → mapToCurve.val.base ⁻¹' {q} = {inverse q.val}) ∧
    ∀ q : P 2, q ∈ curve → q ≠ node →
      (standard 2).RegularAt (standard 1) inverse q ∧ nu (inverse q) = q :=
  ⟨finite,onto,map_val,fibre_node,param_inj.ne (by norm_num),fibre_other,
    fun _ h hn ↦ ⟨inverse_regular hn,nu_inverse h hn⟩⟩

theorem example_2_47 :
    (standard 2).AnalyticSubset curve ∧ IsComplexSpace J.object ∧ Reduced J.object ∧
    GloballyIrreducible J.object ∧ Dimension.Pure J.object 1 ∧
    (∀ p : J.base, SingularAt J.object p ↔ p = origin) ∧
    ¬ IrreducibleAt J.object origin ∧
    components curve_space (analytic_top curve_space origin) = {localBranch 1,localBranch (-1)} ∧
    (components curve_space (analytic_top curve_space origin)).card = 2 ∧
    (∀ Z, Component J.object origin ⊤ Z → Dimension.ofGerm J.object origin Z = 1) ∧
    HasDerivAt (ordinate 1) 1 0 ∧ HasDerivAt (ordinate (-1)) (-1) 0 :=
  ⟨analytic,curve_space,reduced,global_irreducible,pure,singular_iff,reducible,
    exact_branches,two_branches,fun _ ↦ all_dimension,tangent _,tangent _⟩

end NodalCubic

end ANNS.ChapterIII.ComplexGeometry
