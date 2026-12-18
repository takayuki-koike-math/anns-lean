module

public import ANNS.ChapterIII.CubicPlaneMap
public import ANNS.ChapterIII.SquareRamification

/-! # ANNS III.2.47. The local square root and slopes of the two branches -/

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

theorem root_exists : ∃ h : ℂ → ℂ, AnalyticAt ℂ h 0 ∧ h 0 = 1 ∧
    ∀ᶠ x in 𝓝 0, h x ^ 2 = 1 + x := by
  obtain ⟨g,D,E,hd,he,_,_,h⟩ := Biholomorphic.local_inverse
    (Ramification.Square.analytic 1) (Ramification.Square.derivative one_ne_zero)
    univ_mem univ_mem
  have he' : (1:ℂ) + 0 ∈ E := by simpa [Ramification.Square.sq] using he
  have ha : AnalyticAt ℂ (fun z : ℂ ↦ 1 + z) 0 := analyticAt_const.add analyticAt_id
  refine ⟨g ∘ (fun z ↦ 1 + z),(h.backward _ he').comp ha,?_,?_⟩
  · simpa [Ramification.Square.sq] using h.left hd
  filter_upwards [ha.continuousAt.preimage_mem_nhds (h.target.mem_nhds he')] with x hx
  exact h.right hx

def root := root_exists.choose

theorem root_analytic : AnalyticAt ℂ root 0 := root_exists.choose_spec.1

theorem root_zero : root 0 = 1 := root_exists.choose_spec.2.1

theorem root_square : ∀ᶠ x in 𝓝 0, root x ^ 2 = 1 + x := root_exists.choose_spec.2.2

def ordinate (c x : ℂ) := c * x * root x

theorem ordinate_zero (c : ℂ) : ordinate c 0 = 0 := by simp [ordinate]

theorem ordinate_analytic (c : ℂ) : AnalyticAt ℂ (ordinate c) 0 :=
  (analyticAt_const.mul analyticAt_id).mul root_analytic

theorem tangent (c : ℂ) : HasDerivAt (ordinate c) c 0 := by
  have h := ((hasDerivAt_id' (0 : ℂ)).const_mul c).mul root_analytic.differentiableAt.hasDerivAt
  simpa [root_zero] using! h

end NodalCubic

end ANNS.ChapterIII.ComplexGeometry
