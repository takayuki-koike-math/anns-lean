module

public import ANNS.ChapterIII.CubicCrossing
public import ANNS.ChapterIII.FiniteHolomorphicMap

/-! # ANNS III.2.47. The finite surjective morphism to the reduced cubic -/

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

theorem kills : J.Vanishes (Atlas.morphism nu_regular) := by
  intro U s hs
  apply ReducedFunctions.ext (space 1) (Components.manifold_reduced (manifold 1))
  intro p
  rw [map_zero]
  exact (LocRingSpC.remark_3_95 (Atlas.morphism nu_regular) p s).trans
    ((vanishing_iff s).mp hs _ (nu_mem p.val))

def mapToCurve : (standard 1).object ⟶ J.object := J.lift (Atlas.morphism nu_regular) kills

theorem map_comp : mapToCurve ≫ J.inclusionMap = Atlas.morphism nu_regular :=
  J.lift_comp _ _

theorem map_val (p : P 1) : J.j (mapToCurve.val.base p) = nu p := J.lift_base (Atlas.morphism nu_regular) kills p

theorem onto : Function.Surjective (mapToCurve.val.base) := by
  intro q
  obtain ⟨p,hp⟩ := range_nu.ge (support.le q.property)
  exact ⟨p,Subtype.ext ((map_val p).trans hp)⟩

theorem fibre (q : J.base) : mapToCurve.val.base ⁻¹' {q} = nu ⁻¹' {q.val} := by
  ext p
  exact (Subtype.ext_iff (a1 := (mapToCurve.val.base p : J.base)) (a2 := q)).trans
    (iff_of_eq (congrArg (· = q.val) (map_val p)))

theorem fibre_node : mapToCurve.val.base ⁻¹' {origin} = {param 1,param (-1)} := by
  rw [fibre]
  exact Set.ext node_iff

theorem fibre_other (q : J.base) (hq : q ≠ origin) :
    mapToCurve.val.base ⁻¹' {q} = {inverse q.val} := by
  have hn : q.val ≠ node := fun he ↦ hq (Subtype.ext he)
  rw [fibre]
  ext p
  change nu p = q.val ↔ p = inverse q.val
  exact ⟨fun he ↦ (off_node (support.le q.property) hn).unique he
    (nu_inverse (support.le q.property) hn),fun he ↦ he.symm ▸ nu_inverse (support.le q.property) hn⟩

theorem finite : Ramification.FiniteMap mapToCurve := by
  let : CompactSpace (standard 1).object.space := (standard_manifold 1).2.2
  let := curve_space.hausdorff
  have hc : Continuous (fun p : (standard 1).object.space ↦ (mapToCurve.val.base p : J.object.space)) :=
    mapToCurve.val.base.hom.continuous
  refine ⟨Continuous.isProperMap (X := (standard 1).object.space) (Y := J.object.space) hc,
    fun q ↦ ?_⟩
  by_cases he : q = origin
  · rw [he,fibre_node]
    exact (Set.finite_singleton _).insert _
  rw [fibre_other q he]
  exact Set.finite_singleton _

end NodalCubic

end ANNS.ChapterIII.ComplexGeometry
