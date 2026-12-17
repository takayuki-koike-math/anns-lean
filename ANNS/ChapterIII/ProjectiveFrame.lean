module

public import ANNS.ChapterIII.ManifoldMaps
public import ANNS.ChapterI.ProjectiveSeparation
public import ANNS.ChapterI.ProjectiveMaps

/-! # ANNS III.2.3(iii). Affine coordinates on lines, indexed by a choice of nonzero coordinate -/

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

namespace ProjectiveAtlas

variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E'] [NormedSpace ℂ E']

abbrev Frame (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (n : ℕ) :=
  E ≃L[ℂ] ℂ × H n

def pivot (j : Fin (n+1)) : Frame (H (n+1)) n :=
  LinearEquiv.toContinuousLinearEquiv
    { toEquiv := (Fin.insertNthEquiv (fun _ ↦ ℂ) j).symm
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }

def lead (e : Frame E n) := (ContinuousLinearMap.fst ℂ ℂ (H n)).comp e.toContinuousLinearMap

def rest (e : Frame E n) := (ContinuousLinearMap.snd ℂ ℂ (H n)).comp e.toContinuousLinearMap

def vector (e : Frame E n) (z : H n) := e.symm (1,z)

theorem lead_vector (e : Frame E n) (z : H n) : lead e (vector e z) = 1 :=
  congrArg Prod.fst (e.apply_symm_apply (1,z))

theorem rest_vector (e : Frame E n) (z : H n) : rest e (vector e z) = z :=
  congrArg Prod.snd (e.apply_symm_apply (1,z))

theorem vector_ne (e : Frame E n) (z : H n) : vector e z ≠ 0 :=
  fun he ↦ one_ne_zero ((lead_vector e z).symm.trans
    ((congrArg (lead e) he).trans (map_zero _)))

theorem vector_analytic (e : Frame E n) (z : H n) : AnalyticAt ℂ (vector e) z :=
  (e.symm.analyticAt (1,z)).comp (f := fun y ↦ (1,y)) (analyticAt_const.prod analyticAt_id)

def point (e : Frame E n) (z : H n) : ℙ ℂ E :=
  Projectivization.mk ℂ (vector e z) (vector_ne e z)

theorem point_mem (e : Frame E n) (z : H n) : point e z ∈ chartDomain (lead e) :=
  (mem_chartDomain_mk _ _ _).mpr (by rw [lead_vector]; exact one_ne_zero)

theorem continuous_point (e : Frame E n) : Continuous (point e) :=
  Projectivization.continuous_mk
    (continuous_iff_continuousAt.mpr fun z ↦ (vector_analytic e z).continuousAt) (vector_ne e)

def ratios (e : Frame E n) (p : ℙ ℂ E) : H n := rest e (normalized (lead e) p)

theorem ratios_mk (e : Frame E n) {v : E} (hv : v ≠ 0) :
    ratios e (Projectivization.mk ℂ v hv) = (lead e v)⁻¹ • rest e v :=
  map_smul _ _ _

theorem ratios_pivot (j : Fin (n+1)) {v : H (n+1)} (hv : v ≠ 0) (k : Fin n) :
    ratios (pivot j) (Projectivization.mk ℂ v hv) k = v (j.succAbove k) / v j := by
  rw [ratios_mk,div_eq_inv_mul]
  rfl

end ProjectiveAtlas

end ANNS.ChapterIII.ComplexGeometry
