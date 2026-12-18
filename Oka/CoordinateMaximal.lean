module

public import Oka.CoordinateSystem

/-! Coordinate differences generate the analytic maximal ideal and form a regular system on every open chart. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Coordinate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing RingTheory.Sequence RegularSequence
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {I : Type} [Fintype I] {p : Y} {U V : Opens Y}
variable (c : Patch B I)

variable (p : Y)

theorem spans : Spans (unthick B) p (params c p) := by
  let _ := StalkRing.ring (unthick B) p
  let e := stalkEquiv c p
  let J := Ideal.ofList ((params c p).map (global B.R p))
  have hj : Ideal.map e.toRingHom J = RingHom.ker HolGerm.value := by
    unfold J e
    rw [Ideal.map_ofList,image_list]
    exact span_all (fun _ => Finset.mem_toList.mpr (Finset.mem_univ _))
  change J = maximal (unthick B) p
  ext z
  have h : e z ∈ Ideal.map e.toRingHom J ↔ z ∈ J := by
    rw [Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective]
    exact ⟨by rintro ⟨w,hw,he⟩; rwa [← e.injective he],fun he => ⟨z,he,rfl⟩⟩
  rw [← h,hj,RingHom.mem_ker,mem_maximal]
  exact iff_of_eq (congrArg (· = 0) (eval_stalk c p z))

theorem base_regular : BaseRegular (unthick B) p (params c p) := by
  let _ := StalkRing.ring (unthick B) p
  let e := stalkEquiv c p
  apply (LocalBase.transfer e.toRingHom e.toAddEquiv (fun r x => e.map_mul r x)
    ((params c p).map (global B.R p))).mpr
  unfold e
  rw [image_list]
  exact Coordinate.regular (Finset.nodup_toList _)
end Oka.Grauert.Coordinate
