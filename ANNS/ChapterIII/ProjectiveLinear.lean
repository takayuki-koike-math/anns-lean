module

public import ANNS.ChapterIII.ProjectiveManifold
public import ANNS.ChapterI.ProjectiveMaps

/-! # ANNS III.2.3(iii). Projectivization of injective linear maps -/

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

variable (b : E ≃L[ℂ] H (n+1)) (d : E' ≃L[ℂ] H (m+1))

theorem map_regular (f : E →L[ℂ] E') (hf : Function.Injective f) :
    (atlas b).Regular (atlas d) (Projectivization.map f.toLinearMap hf) := by
  intro p
  let u := chosen b p
  let q := Projectivization.map f.toLinearMap hf p
  let v := chosen d q
  refine ⟨(Projectivization.continuous_map hf f.continuous).continuousAt,?_⟩
  have hn (z : H n) : f (vector u z) ≠ 0 :=
    fun hz ↦ vector_ne u z (hf (hz.trans (map_zero _).symm))
  apply ratio_analytic v hn ((f.analyticAt _).comp (vector_analytic u (ratios u p)))
  change Projectivization.map f.toLinearMap hf (point u (ratios u p)) ∈ chartDomain (lead v)
  rw [point_ratios u ((atlas b).mem p)]
  exact (atlas d).mem q

def change (e : E ≃L[ℂ] E') : (atlas b).Biholo (atlas d) :=
  ⟨(ANNS.Projective.congr e).toEquiv, map_regular b d e.toContinuousLinearMap e.injective,
    map_regular d b e.symm.toContinuousLinearMap e.symm.injective⟩

theorem change_mk (e : E ≃L[ℂ] E') (v : E) (h : v ≠ 0) :
    (change b d e).e (Projectivization.mk ℂ v h) =
      Projectivization.mk ℂ (e v) ((map_ne_zero_iff e e.injective).mpr h) := rfl

end ProjectiveAtlas

end ANNS.ChapterIII.ComplexGeometry
