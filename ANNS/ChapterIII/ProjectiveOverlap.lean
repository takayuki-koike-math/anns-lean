module

public import ANNS.ChapterIII.ProjectiveFrame

/-! # ANNS III.2.3(iii). Projective charts and the rational coordinate changes -/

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

theorem point_ratios (e : Frame E n) {p : ℙ ℂ E} (hp : p ∈ chartDomain (lead e)) :
    point e (ratios e p) = p := by
  have he : vector e (ratios e p) = normalized (lead e) p := by
    apply e.injective
    rw [vector,e.apply_symm_apply]
    exact Prod.ext (normalized_coordinate _ _ hp).symm rfl
  exact (congrArg (Projectivization.mk' ℂ) (Subtype.ext he :
      (⟨vector e (ratios e p),vector_ne e _⟩ : {v : E // v ≠ 0}) =
      ⟨normalized (lead e) p,normalized_ne_zero _ _ hp⟩)).trans (mk_normalized _ _ hp)

theorem ratios_point (e : Frame E n) (z : H n) : ratios e (point e z) = z := by
  rw [point,ratios_mk,lead_vector,inv_one,one_smul,rest_vector]

def localMap (e : Frame E n) : OpenPartialHomeomorph (ℙ ℂ E) (H n) where
  toFun := ratios e
  invFun := point e
  source := chartDomain (lead e)
  target := univ
  map_source' _ _ := mem_univ _
  map_target' z _ := point_mem e z
  left_inv' _ hp := point_ratios e hp
  right_inv' z _ := ratios_point e z
  open_source := isOpen_chartDomain _
  open_target := isOpen_univ
  continuousOn_toFun := (rest e).continuous.comp_continuousOn (continuousOn_normalized _)
  continuousOn_invFun := (continuous_point e).continuousOn

def affine (e : Frame E n) : Chart (ℙ ℂ E) := ⟨n,localMap e⟩

theorem ratio_analytic (d : Frame E m) {u : H n → E} (h : ∀ z, u z ≠ 0)
    {z : H n} (hu : AnalyticAt ℂ u z)
    (hz : Projectivization.mk ℂ (u z) (h z) ∈ chartDomain (lead d)) :
    AnalyticAt ℂ (fun w ↦ ratios d (Projectivization.mk ℂ (u w) (h w))) z := by
  have hd := ((lead d).analyticAt _).comp hu
  have hn : (lead d ∘ u) z ≠ 0 := (mem_chartDomain_mk _ _ _).mp hz
  apply ((hd.inv hn).smul (((rest d).analyticAt _).comp hu)).congr
  exact Eventually.of_forall fun w ↦ (ratios_mk _ _).symm

theorem transition (e : Frame E n) (d : Frame E m) {p : ℙ ℂ E}
    (he : p ∈ (affine e).e.source) (hd : p ∈ (affine d).e.source) :
    Chart.RegularAt (affine e) (affine d) id p := by
  refine ⟨continuousAt_id,?_⟩
  apply ratio_analytic d (vector_ne e) (vector_analytic e (ratios e p))
  change point e (ratios e p) ∈ _
  rw [point_ratios e he]
  exact hd

end ProjectiveAtlas

end ANNS.ChapterIII.ComplexGeometry
