module

public import ANNS.ChapterIII.CubicGlobal
public import ANNS.ChapterIII.CubicGraphs
public import ANNS.ChapterIII.SmoothAnalyticGerm

/-! # ANNS III.2.47. The two smooth branches are analytic, irreducible and incomparable -/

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

abbrev germ (c : ℂ) := setGerm (standard 2).object node (branch c)

theorem branch_analytic (c : ℂ) : Analytic (standard 2).object node (germ c) := by
  let g (z : H 2) := z 1 - ordinate c (z 0)
  have h0 : AnalyticAt ℂ (ordinate c ∘ (fun z : H 2 ↦ z 0)) 0 :=
    (ordinate_analytic c).comp (f := fun z : H 2 ↦ z 0) (coord 0 (0 : H 2))
  have hg : AnalyticAt ℂ g 0 := (coord 1 _).sub h0
  have he (z : H 2) : ratios zChart (plane z) = z := ratios_point _ _
  have h : (standard 2).Good (g ∘ ratios zChart) node := by
    apply reflects 0 (g ∘ ratios zChart)
    rw [show (g ∘ ratios zChart) ∘ plane = g from funext fun z ↦ congrArg g (he z)]
    exact hg
  apply of_good_single h
  rw [node,← plane_open.map_nhds_eq,Filter.eventually_map]
  exact Eventually.of_forall fun z ↦ by
    rw [← Set.mem_preimage,preimage_branch,Function.comp_apply,he]
    exact (sub_eq_zero (a := z 1) (b := ordinate c (z 0))).symm

theorem branch_irreducible (c : ℂ) : Irreducible (standard 2).object node (germ c) :=
  (smooth c).irreducible (space 2) (branch_analytic c)

theorem branch_dimension (c : ℂ) :
    Dimension.ofGerm (standard 2).object node (germ c) = 1 := by
  simpa using (smooth c).dimension

theorem germ_le {c d : ℂ} (h : germ c ≤ germ d) : c = d := by
  have h' : ∀ᶠ z : H 2 in 𝓝 0, plane z ∈ branch c → plane z ∈ branch d :=
    (plane_regular.continuous.continuousAt (x := 0)).eventually (set_le.mp h)
  have hg : ∀ᶠ z : H 2 in 𝓝 0, z ∈ graph c → z ∈ graph d := by
    simpa only [← preimage_branch,Set.mem_preimage] using h'
  have ht : Tendsto (fun x : ℂ ↦ ![x,ordinate c x]) (𝓝 0) (𝓝 (0 : H 2)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    fin_cases i
    · exact tendsto_id
    simpa only [ordinate_zero] using! (ordinate_analytic c).continuousAt.tendsto
  have e : ordinate c =ᶠ[𝓝 0] ordinate d :=
    (ht.eventually hg).mono fun _ h ↦ h rfl
  exact ((tangent c).congr_of_eventuallyEq e.symm).unique (tangent d)

end NodalCubic

end ANNS.ChapterIII.ComplexGeometry
