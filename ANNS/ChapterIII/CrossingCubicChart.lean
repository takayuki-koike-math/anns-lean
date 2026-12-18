module

public import ANNS.ChapterIII.CrossingInverse
public import ANNS.ChapterIII.CubicRegular

/-! # ANNS III.2.69. The two transverse graph equations furnish a common holomorphic coordinate system. -/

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

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Crossings

open Dimension LocalEquation Along
open scoped ENat nonZeroDivisors

open Atlas ANNS.Projective ProjectiveAtlas
open scoped LinearAlgebra.Projectivization

namespace Cubic
open NodalCubic

def ε : Fin 2 → ℂ := ![1,-1]
def straight (v : H 2) (j : Fin 2) := v 1 - ordinate (ε j) (v 0)

theorem analytic : AnalyticAt ℂ straight (0 : H 2) := by
  apply (analyticAt_pi_iff (f := fun j v ↦ straight v j)).mpr
  intro j
  exact (Oka.Grauert.Coordinate.analytic_coord 1 _).sub
    ((ordinate_analytic (ε j)).comp_of_eq (Oka.Grauert.Coordinate.analytic_coord 0 _) rfl)

theorem differential (v : H 2) (j : Fin 2) :
    fderiv ℂ straight 0 v j = v 1 - ε j * v 0 := by
  let P (i : Fin 2) : H 2 →L[ℂ] ℂ := ContinuousLinearMap.proj i
  have he : HasFDerivAt (fun z ↦ straight z j) (P 1 - ε j • P 0) 0 :=
    (P 1).hasFDerivAt.sub ((tangent (ε j)).comp_hasFDerivAt_of_eq _
      (P 0).hasFDerivAt rfl)
  have hd := he.fderiv
  rw [fderiv_apply analytic.differentiableAt] at hd
  exact congrArg (fun t : H 2 →L[ℂ] ℂ ↦ t v) hd

theorem bijective : Function.Bijective (fderiv ℂ straight 0) := by
  have hi : Function.Injective (fderiv ℂ straight 0) := by
    intro z w e
    have h := congrFun e 0
    have k := congrFun e 1
    rw [differential,differential] at h k
    change z 1 - 1 * z 0 = w 1 - 1 * w 0 at h
    change z 1 - (-1) * z 0 = w 1 - (-1) * w 0 at k
    funext i
    fin_cases i
    · change z 0 = w 0
      linear_combination (k - h) / 2
    · change z 1 = w 1
      linear_combination (k + h) / 2
  exact ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩

theorem at_node : NormalAt (standard 2).object curve node := by
  apply NormalAt.open_image (R := (plain 2).object) (x := (0 : H 2)) (E := curve) chartMap
  change NormalAt (plain 2).object (plane ⁻¹' curve) (0 : H 2)
  rw [NodalCubic.preimage]
  apply of_inverse (s := Finset.univ) Finset.univ_nonempty analytic bijective
  filter_upwards [crossing] with z hz
  rw [hz]
  simp [straight,graph,ε,Fin.exists_fin_two,ordinate_zero,sub_eq_zero]

end Cubic

end Crossings

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
