module

public import Oka.SubspaceImage

/-! Restricted coefficients generate the pushed ring over a subspace. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.FiniteMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
variable {π : V → B} {Z : Set V} {D : Set B}
open Transfer Second AnalyticSheaf SiteSections Intrinsic
namespace FiniteOn
variable (h : FiniteOn π Z D)
variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ B]
local notation "𝒪" => structureOn B D
local notation "R" => structureOn V Z
local notation "M" => h.subspaceRing

theorem subspace_isFiniteType : (M).IsFiniteType := by
  apply isFiniteType_of_generators
  intro p
  have hp := p.property
  obtain ⟨I,fi,G,hG,hgen⟩ := h.sections hp
  have hGa := h.closed hp (F := fun z => ∀ i, AnalyticAt ℂ (G i) z)
    (fun z hz => Filter.eventually_all.mpr (fun i => (hG z hz i).eventually_analyticAt))
  obtain ⟨L,hLsub,hL,hpL⟩ := mem_nhds_iff.mp (hGa.and hgen)
  let U : Opens D := ⟨Subtype.val ⁻¹' L, hL.preimage continuous_subtypeVal⟩
  let s (i : I) : (M).val.obj (op U) := ofSubFunction h U (G i) (fun x z hz =>
    ⟨G i,(hLsub x.property).1 z hz i, Eventually.of_forall (fun _ _ => rfl)⟩)
  suffices hspan : ∀ (W : Over U) (t : (M).val.obj (op W.left)) (p : D), p ∈ W.left →
      ∃ (T : Over U) (j : T ⟶ W), p ∈ T.left ∧
        res (M) j.left t ∈ Submodule.span ((𝒪).obj.obj (op T.left))
          (Set.range (fun i => res (M) T.hom (s i))) from
    ⟨U,hpL,generatingSections_over_of_locally_span (M) U s hspan,
      { finite := inferInstanceAs (Finite I) }⟩
  intro W t q hq
  obtain ⟨f,he,hf⟩ := sub_function h W.left t
  obtain ⟨c,hc,hce⟩ := (hLsub (W.hom.le hq)).2 f (hf ⟨q,hq⟩)
  have ha := Filter.eventually_all.mpr (fun i => (hc i).eventually_analyticAt)
  have hloc := h.closed q.property hce
  obtain ⟨N,hNsub,hN,hqN⟩ := mem_nhds_iff.mp (ha.and hloc)
  let Topen : Opens D := W.left ⊓ ⟨Subtype.val ⁻¹' N, hN.preimage continuous_subtypeVal⟩
  let T : Over U := Over.mk (homOfLE (show Topen ≤ U from inf_le_left.trans W.hom.le))
  let j : T ⟶ W := Over.homMk (homOfLE inf_le_left)
  let a (i : I) : Third.WeakSection B D D Topen := scalar B D Topen (c i)
    (fun r => holNear_analytic.mpr ((hNsub r.property.2).1 i))
  refine ⟨T,j,⟨hq,hqN⟩,?_⟩
  apply (Submodule.mem_span_range_iff_exists_fun _).mpr
  refine ⟨a,?_⟩
  apply evalSub_ext h
  intro r z
  rw [map_sum,evalSub_res,he]
  have hv (i : I) : h.evalSub r z (a i • res (M) T.hom (s i)) =
      c i r.val * G i z.val := by rw [evalSub_smul]; rfl
  simp only [hv]
  have hh := (hNsub r.property.2).2 z z.property z.property.1
  rw [z.property.2] at hh
  exact hh.symm

end FiniteOn

end Oka.FiniteMap
