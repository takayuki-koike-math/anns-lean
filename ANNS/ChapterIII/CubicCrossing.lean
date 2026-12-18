module

public import ANNS.ChapterIII.CubicBranch
public import ANNS.ChapterIII.ClosedBranchTransfer

/-! # ANNS III.2.47. The nodal decomposition in the plane and the intrinsic dimensions -/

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

theorem support : J.support = curve := support_vanishing analytic_curve

theorem curve_space : IsComplexSpace J.object :=
  (Reduction.canonical (space 2) analytic_curve).2.1

theorem reduced : Reduced J.object :=
  (Reduction.canonical (space 2) analytic_curve).2.2.1

def origin : J.base := ⟨node,support.ge node_mem⟩

def localBranch (c : ℂ) := setGerm J.object origin (J.j ⁻¹' branch c)

theorem branch_cover :
    germ 1 ⊔ germ (-1) = setGerm (standard 2).object node J.support := by
  rw [germ,germ,← set_union,support]
  apply setGerm_eq.mpr
  change branch 1 ∪ branch (-1) =ᶠ[𝓝 (plane 0)] curve
  rw [← plane_open.map_nhds_eq]
  change (plane ⁻¹' (branch 1 ∪ branch (-1))) =ᶠ[𝓝 0] plane ⁻¹' curve
  rw [Set.preimage_union,preimage_branch,preimage_branch,preimage]
  exact crossing.symm

theorem localDimension {c : ℂ} (hc : c = 1 ∨ c = -1) :
    Dimension.ofGerm J.object origin (localBranch c) = 1 := by
  refine (trace_dimension J origin (branch c) ?_).trans (branch_dimension c)
  rcases hc with rfl|rfl
  · exact le_sup_left.trans_eq branch_cover
  exact le_sup_right.trans_eq branch_cover

end NodalCubic

end ANNS.ChapterIII.ComplexGeometry
