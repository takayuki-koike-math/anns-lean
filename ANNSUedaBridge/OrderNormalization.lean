module

public import ANNSUedaBridge.GermRepresent
public import ANNSUedaBridge.OrderError

/-! # ANNS IV.6.10. The nonzero normalization scalar on derived H¹. -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry Ueda.Formal TopologicalSpace
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}


open ANNS.ChapterIV.GermCohomology
namespace Line
variable {m n : ℕ} {I J K H : Type} {U : J → Set X} {P : Line U}

namespace InfinitesimalLayer

def onH (C : Set X) (n : ℕ) (z : ℂ) : (degree C n).HOne →+ (degree C n).HOne :=
  (degree C n).induce (degree C n) (scale n z) (scale_section n z)

variable {W : I → Opens C}

theorem onH_cycle (z : ℂ) (c : Cycle (degree C n) W) :
    onH C n z c.cohomology =
      (c.transform (degree C n) (scale n z) (scale_section n z)).cohomology :=
  (c.transformed _ _ _).symm

theorem onH_inv (z : ℂ) (hz : z ≠ 0) (x : (degree C n).HOne) :
    onH C n z⁻¹ (onH C n z x) = x := by
  obtain ⟨I,U,c,rfl⟩ := Cycle.represents x
  rw [onH_cycle]
  refine Cycle.induce _ c (scale n z⁻¹) (scale_section n z⁻¹) ?_
  intro i j p hi hj
  exact (scale_product n z⁻¹ z p (c.val i j p hi hj)).trans (by rw [inv_mul_cancel₀ hz,scale_one])

theorem onH_zero (z : ℂ) (hz : z ≠ 0) (x : (degree C n).HOne) :
    onH C n z x = 0 ↔ x = 0 := by
  refine ⟨fun h => ?_,fun h => by rw [h,map_zero]⟩
  rw [← onH_inv z hz x,h,map_zero]

def normalization : ℂ := (2 * (Real.pi : ℂ) * Complex.I)⁻¹

theorem normalization_ne : normalization ≠ 0 :=
  inv_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
    Complex.I_ne_zero)

end InfinitesimalLayer
open InfinitesimalLayer

/-- Convert the fixed-frame convention to the normalized one. -/
def JetSection.normalized (s : P.JetSection C n) (hs : s.Generates)
    (hc : C ⊆ ⋃ i,U i) := onH C n normalization (s.obs hs hc)

end Line

end
end ANNS.ChapterIV.SmoothCurve
