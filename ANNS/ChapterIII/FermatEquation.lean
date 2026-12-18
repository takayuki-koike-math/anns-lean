module

public import ANNS.ChapterIII.ProjectiveManifold
public import ANNS.ChapterIII.AnalyticZeroSet

/-! # ANNS III.2.53. Homogeneous equation and all three affine charts of the Fermat cubic -/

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

namespace Fermat

abbrev Plane := ℙ ℂ (H 3)
abbrev P := standard 2

def cubic (v : H 3) : ℂ := ∑ j, v j ^ 3
def curve : Set Plane := {p | cubic p.rep = 0}

def equation (z : H 2) : ℂ := z 0 ^ 3 + z 1 ^ 3 + 1

theorem homogeneous (a : ℂ) (v : H 3) : cubic (a • v) = a ^ 3 * cubic v := by
  simp only [cubic,Pi.smul_apply,smul_eq_mul,mul_pow,Finset.mul_sum]

theorem mem_mk {v : H 3} (hv : v ≠ 0) :
    Projectivization.mk ℂ v hv ∈ curve ↔ cubic v = 0 := by
  change cubic (Projectivization.mk ℂ v hv).rep = 0 ↔ _
  obtain ⟨a,ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
  rw [← ha,Units.smul_def,homogeneous,mul_eq_zero]
  simp [a.ne_zero]

theorem in_chart (j : Fin 3) (z : H 2) : cubic (vector (pivot j) z) = equation z := by
  have h : vector (pivot j) z j = 1 := lead_vector (pivot j) z
  have e (k : Fin 2) : vector (pivot j) z (j.succAbove k) = z k :=
    congrFun (rest_vector (pivot j) z) k
  unfold cubic equation
  rw [Fin.sum_univ_succAbove _ j,h,Fin.sum_univ_two,e,e,one_pow,add_comm]

theorem point_iff (j : Fin 3) (z : H 2) :
    point (pivot j) z ∈ curve ↔ equation z = 0 :=
  (mem_mk (vector_ne (pivot j) z)).trans (iff_of_eq (congrArg (· = 0) (in_chart j z)))

theorem cover_point (p : Plane) : ∃ j : Fin 3, p ∈ (affine (pivot j)).e.source :=
  cover (ContinuousLinearEquiv.refl ℂ (H 3)) p

theorem chart_iff (j : Fin 3) {p : Plane} (h : p ∈ (affine (pivot j)).e.source) :
    p ∈ curve ↔ equation (ratios (pivot j) p) = 0 := by
  rw [← point_iff,point_ratios (pivot j) h]

theorem nonempty : curve.Nonempty := by
  refine ⟨point (pivot 2) ![-1,0],(point_iff _ _).mpr ?_⟩
  norm_num [equation]

end Fermat

end ANNS.ChapterIII.ComplexGeometry
