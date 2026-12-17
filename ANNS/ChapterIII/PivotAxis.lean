module

public import ANNS.ChapterIII.ProjectiveManifold
public import ANNS.ChapterIII.CurveCoefficient
public import ANNS.ChapterIII.TangentCoordinateFrames

/-! # ANNS III.2.23. The standard atlas uses the prescribed pivot at each coordinate axis -/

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

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

open ANNS.Projective Atlas
open scoped LinearAlgebra.Projectivization

namespace ProjectiveMetric

open ProjectiveAtlas FubiniStudy HolBundle
open scoped ComplexConjugate ComplexOrder Matrix

abbrev Space (n : ℕ) := ℙ ℂ (H (n+1))

abbrev basis (n : ℕ) := ContinuousLinearEquiv.refl ℂ (H (n+1))

abbrev pureStd (n : ℕ) : (standard n).Pure n := ProjectiveAtlas.pure (basis n)

abbrev normalizedVec (j : Fin (n+1)) (z : H n) := vector (pivot j) z

theorem vector_at (j : Fin (n+1)) (z : H n) : normalizedVec j z j = 1 :=
  lead_vector (pivot j) z

theorem vector_away (j : Fin (n+1)) (z : H n) (k : Fin n) :
    normalizedVec j z (j.succAbove k) = z k :=
  congrFun (rest_vector (pivot j) z) k

theorem vector_sq (j : Fin (n+1)) (z : H n) : FubiniStudy.sq (normalizedVec j z) = radial 1 z := by
  rw [FubiniStudy.sq,Fin.sum_univ_succAbove _ j,vector_at,norm_one,one_pow,radial,one_mul]
  simp only [vector_away,FubiniStudy.sq]

abbrev axis (j : Fin (n+1)) : Space n := point (pivot j) 0

theorem axis_vector (j : Fin (n+1)) : normalizedVec j 0 = Pi.single j 1 := by
  funext k
  by_cases h : k = j
  · rw [h,vector_at,Pi.single_eq_same]
  obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq h
  rw [vector_away,Pi.single_eq_of_ne h]
  rfl

theorem axis_window (j k : Fin (n+1)) (h : axis j ∈ (localMap (pivot k)).source) :
    k = j := by
  have he : normalizedVec j 0 k ≠ 0 :=
    (mem_chartDomain_mk (lead (pivot k)) _ _).mp h
  by_contra hkj
  exact he (by rw [axis_vector,Pi.single_eq_of_ne hkj])

theorem axis_chart (j : Fin (n+1)) :
    (pureStd n).coord (axis j) = localMap (pivot j) := by
  let k := (ProjectiveAtlas.cover (basis n) (axis j)).choose
  have hk : k = j := axis_window j k (ProjectiveAtlas.cover (basis n) (axis j)).choose_spec
  change localMap (pivot k) = _
  rw [hk]

end ProjectiveMetric

end ANNS.ChapterIII.ComplexGeometry
