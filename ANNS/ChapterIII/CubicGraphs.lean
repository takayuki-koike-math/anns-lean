module

public import ANNS.ChapterIII.CubicRoot
public import ANNS.ChapterIII.CubicHolomorphic
public import ANNS.ChapterIII.RegularSheetPoint

/-! # ANNS III.2.47. Factorization, implicit graphs and smooth one-dimensional sheets -/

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

open Parametrization AnalyticGeometry

def graph (c : ℂ) := {z : H 2 | z 1 = ordinate c (z 0)}

def branch (c : ℂ) := plane '' graph c

theorem preimage_branch (c : ℂ) : plane ⁻¹' branch c = graph c :=
  Set.preimage_image_eq _ plane_inj

theorem factors : ∀ᶠ z : H 2 in 𝓝 0,
    z 1 ^ 2 - z 0 ^ 2 * (1 + z 0) = (z 1 - z 0 * root (z 0)) * (z 1 + z 0 * root (z 0)) := by
  filter_upwards [(coord 0 (0 : H 2)).continuousAt.eventually root_square] with z hz
  rw [← hz]
  ring

theorem crossing : affinePart =ᶠ[𝓝 0] graph 1 ∪ graph (-1) := by
  filter_upwards [factors] with z hz
  change z 1 ^ 2 = z 0 ^ 2 * (1 + z 0) ↔ z 1 = ordinate 1 (z 0) ∨ z 1 = ordinate (-1) (z 0)
  rw [← sub_eq_zero,hz,mul_eq_zero,sub_eq_zero,add_eq_zero_iff_eq_neg]
  simp [ordinate]

def project (z : H 2) : H 1 := ![z 0]

def sectionMap (c : ℂ) (u : H 1) : H 2 := ![u 0,ordinate c (u 0)]

theorem sheet (c : ℂ) : LocalSheet project (graph c) 0 := by
  refine ⟨?_,sectionMap c,?_,?_,Eventually.of_forall fun u ↦ ⟨rfl,?_⟩,
    Eventually.of_forall fun z h ↦ ?_⟩
  · apply (analyticAt_pi_iff (f := fun i z ↦ project z i)).mpr
    intro i
    fin_cases i
    exact coord 0 _
  · apply (analyticAt_pi_iff (f := fun i z ↦ sectionMap c z i)).mpr
    intro i
    fin_cases i
    · exact coord 0 _
    exact (ordinate_analytic c).comp (f := fun z : H 1 ↦ z 0) (coord 0 (project 0))
  · funext i
    fin_cases i <;> simp [sectionMap,project,ordinate_zero]
  · funext i
    fin_cases i
    rfl
  · funext i
    fin_cases i
    · rfl
    exact Eq.symm h

theorem smooth (c : ℂ) : SmoothLocus.At (standard 2).object (branch c) node 1 := by
  apply SmoothLocus.open_image (R := (plain 2).object) (x := (0 : H 2)) chartMap (branch c)
  change SmoothLocus.At (plain 2).object (plane ⁻¹' branch c) (0 : H 2) 1
  rw [preimage_branch]
  exact Euclidean.sheet_at (sheet c)

end NodalCubic

end ANNS.ChapterIII.ComplexGeometry
