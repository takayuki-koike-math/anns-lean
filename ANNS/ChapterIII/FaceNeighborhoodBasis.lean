module

public import ANNS.ChapterIII.FaceStructure
public import Mathlib.Topology.Algebra.Module.LocallyConvex

/-! # Neighborhoods of an open simplex at points of its closure

Convex neighborhoods in the full product of barycentric coordinates cut
each open simplex in a preconnected set, even at a point on its boundary.
No finiteness of the whole vertex set is required.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

open Set Filter Topology ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations.FiniteLift
open CWBridge

variable {ι Y : Type} [TopologicalSpace Y] {T : Triangulation Y ι} {s : Finset ι}

theorem convex_carried (s : Finset ι) : Convex ℝ {x : ι → ℝ | Carried x s} := by
  intro x hx y hy a b ha hb hab
  refine ⟨convex_closedFace s hx.1 hy.1 ha hb hab,?_⟩
  intro i hi
  change 0 < a * x i + b * y i
  by_cases h : a = 0
  · have hb' : b = 1 := by linarith
    simpa only [h,hb',zero_mul,one_mul,zero_add] using hy.2 i hi
  exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne ha (Ne.symm h)) (hx.2 i hi))
    (mul_nonneg hb (hy.2 i hi).le)

theorem stratum_basis (hs : s ∈ T.complex.faces) :
    ∀ y ∈ closure (stratum T s), ∀ U ∈ 𝓝 y,
      ∃ V ∈ 𝓝 y, V ⊆ U ∧ IsPreconnected (V ∩ stratum T s) := by
  intro y _ U hU
  let f : Y → ι → ℝ := fun z => (T.homeomorph z).val
  have hf : IsEmbedding f := IsEmbedding.subtypeVal.comp T.homeomorph.isEmbedding
  rw [hf.isInducing.nhds_eq_comap] at hU
  obtain ⟨W,hW,hsub⟩ := mem_comap.mp hU
  obtain ⟨B,⟨hB,hc⟩,hb⟩ :=
    (LocallyConvexSpace.convex_basis (𝕜 := ℝ) (f y)).mem_iff.mp hW
  refine ⟨f ⁻¹' B,hf.continuous.continuousAt hB,fun _ hz => hsub (hb hz),?_⟩
  apply hf.isInducing.isPreconnected_image.mp
  have he : f '' (f ⁻¹' B ∩ stratum T s) = B ∩ {x | Carried x s} := by
    ext x
    constructor
    · rintro ⟨z,⟨hbz,hz⟩,rfl⟩
      exact ⟨hbz,hz⟩
    rintro ⟨hbx,hx⟩
    let w : realization T.complex := ⟨x,s,hs,hx.1⟩
    have hw : f (T.homeomorph.symm w) = x :=
      congrArg (fun v : realization T.complex => v.val) (T.homeomorph.apply_symm_apply w)
    refine ⟨T.homeomorph.symm w,?_,hw⟩
    change f (T.homeomorph.symm w) ∈ B ∧ Carried (f (T.homeomorph.symm w)) s
    rw [hw]
    exact ⟨hbx,hx⟩
  rw [he]
  exact (hc.inter (convex_carried s)).isPreconnected

theorem stratum_closure [T2Space Y] (hs : s ∈ T.complex.faces) :
    closure (stratum T s) = patch T s := by
  let := complex T
  let i := index s hs
  change closure (stratum T i.2.val) = patch T i.2.val
  rw [← interior_eq T i,← disk_eq T i]
  exact Topology.RelCWComplex.closure_openCell_eq_closedCell

theorem stratum_preconnected (hs : s ∈ T.complex.faces) :
    IsPreconnected (stratum T s) := by
  let i := index s hs
  change IsPreconnected (stratum T i.2.val)
  rw [← cm_open T i.2]
  exact (convex_ball (0 : Fin i.1 → ℝ) 1).isPreconnected.image _
    ((cm T i.2).continuous.mono Metric.ball_subset_closedBall)

theorem stratum_ball (hs : s ∈ T.complex.faces) :
    ∃ n : ℕ, Nonempty (↥(Metric.ball (0 : Fin n → ℝ) 1) ≃ₜ ↥(stratum T s)) := by
  let i := index s hs
  let c := cm T i.2
  refine ⟨i.1,?_⟩
  change Nonempty (↥(Metric.ball (0 : Fin i.1 → ℝ) 1) ≃ₜ ↥(stratum T i.2.val))
  rw [← c.source,← c.target]
  have hc : ContinuousOn c.equiv c.equiv.source := by
    rw [c.source]
    exact c.continuous.mono Metric.ball_subset_closedBall
  exact ⟨{
    toFun := fun x => ⟨_,c.equiv.map_source x.property⟩
    invFun := fun y => ⟨_,c.equiv.map_target y.property⟩
    left_inv := fun x => Subtype.ext (c.equiv.left_inv x.property)
    right_inv := fun y => Subtype.ext (c.equiv.right_inv y.property)
    continuous_toFun := (continuousOn_iff_continuous_domRestrict.mp hc).subtype_mk _
    continuous_invFun := (continuousOn_iff_continuous_domRestrict.mp c.inverse).subtype_mk _ }⟩

end ANNS.ChapterIII.Triangulations.FiniteLift
