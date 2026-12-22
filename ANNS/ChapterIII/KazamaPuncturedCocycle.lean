module

public import ANNS.ChapterIII.KazamaPuncturedAtlas

/-! # ANNS III.2.203. Both gluing conditions expressed internally on the punctured manifold -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama.Suspension.Punctured

set_option backward.defeqAttrib.useBackward true
open Set Filter Function Metric ANNS Topology
open scoped Topology
open ANNS.AnnularCauchy Oka.Cauchy
variable {U V : Opens ℂ} {r R s t ρ : ℝ} {u z w a : ℂ}
variable {F G : ℂ × ℂ → ℂ}
open ComplexGeometry ComplexTangent
variable (A : Windows a) (hu : ‖u‖ = 1) {x y : ℂ × ℂ}
open ANNS.ChapterII.Ringed ComplexGeometry.AnalyticGeometry
open Oka.Transfer ANNS.ChapterIII.SectionTopology ANNS.ChapterIII.Bumping
open scoped ANNS.ChapterIII.SectionTopology
variable {W L : Opens (Total A hu)}
variable (c : Circular U)
open ANNS.ChapterIII.Coherence
attribute [local instance] sheafModule
open OpenModel
set_option maxRecDepth 5700

theorem in_domain : intersection A hu starPlane ≤ M A hu :=
  inf_le_left.trans le_sup_left

def jump (f : Space starPlane) : (model A hu).Ring (PQ A hu) :=
  onM A hu _ (seamOperator A hu f)

theorem jump_at (f : Space starPlane) (x : PQ A hu) :
    (jump A hu f).val x = pointValue A hu (seamOperator A hu f) ⟨x.val.val,x.property⟩ :=
  onM_eval A hu (seamOperator A hu f) x

theorem jump_local (b : ℂ) (x : M A hu) (hx : x ∈ PQ A hu) :
    let s := Atlas.extend (jump A hu (constants b))
    ∀ᶠ y in 𝓝 x, s y = s x := by
  let t := seamOperator A hu (constants b)
  have e (y : M A hu) (hy : y ∈ PQ A hu) :
      Atlas.extend (jump A hu (constants b)) y = Atlas.extend (asRing A hu t) y.val :=
    (Atlas.extend_eq _ ⟨y,hy⟩).trans ((jump_at A hu _ ⟨y,hy⟩).trans
      (Atlas.extend_eq (asRing A hu t) ⟨y.val,hy⟩).symm)
  have n := (continuous_subtypeVal.tendsto x).eventually
    (seam_constant_near A hu b x.val hx)
  filter_upwards [n,(PQ A hu).isOpen.eventually_mem hx] with y h hy
  exact (e y hy).trans (h.trans (e x hx).symm)

theorem split_inside (d : Bound u) (s : (model A hu).Ring (PQ A hu)) :
    ∃ (l : (model A hu).Ring (P A hu)) (r : (model A hu).Ring (Q A hu)) (b : ℂ),
      ∀ x : PQ A hu, s.val x = r.val ⟨x.val,x.property.2⟩ - l.val ⟨x.val,x.property.1⟩ +
        (jump A hu (constants b)).val x := by
  let g := fromM A hu _ (in_domain A hu) s
  obtain ⟨t,b,h⟩ := reduce_to_seam A hu d g
  refine ⟨onM A hu _ t.1,onM A hu _ t.2,b,fun x => ?_⟩
  have f : onM A hu (intersection A hu starPlane) g = s := recover A hu (in_domain A hu) s
  let y : intersection A hu starPlane := ⟨x.val.val,x.property⟩
  have e : s.val x = pointValue A hu g y :=
    (congrArg (fun a : (model A hu).Ring (PQ A hu) => a.val x) f.symm).trans
      (onM_eval A hu g x)
  rw [e,h,pointValue_add,boundary_value,onM_eval,onM_eval,jump_at]
  rfl

def IsDifference (s : (model A hu).Ring (PQ A hu)) : Prop :=
  ∃ (l : (model A hu).Ring (P A hu)) (r : (model A hu).Ring (Q A hu)),
    ∀ x : PQ A hu, s.val x = r.val ⟨x.val,x.property.2⟩ - l.val ⟨x.val,x.property.1⟩

theorem jump_boundary (f : Space starPlane) (h : IsDifference A hu (jump A hu f)) :
    seamOperator A hu f ∈ LinearMap.range (boundary A hu starPlane) := by
  obtain ⟨l,r,e⟩ := h
  let t : chartPair A hu starPlane :=
    (fromM A hu _ le_sup_left l,fromM A hu _ le_sup_right r)
  refine ⟨t,extO A hu fun y => ?_⟩
  let x : PQ A hu := ⟨⟨y.val,in_domain A hu y.property⟩,y.property⟩
  have hl : onM A hu _ t.1 = l := recover A hu le_sup_left l
  have hr : onM A hu _ t.2 = r := recover A hu le_sup_right r
  have j := e x
  rw [jump_at,← hr,← hl,onM_eval,onM_eval] at j
  rw [boundary_value]
  exact j.symm

theorem jump_test (k : Nonresonant u)
    (h : ∀ f : Space starPlane, IsDifference A hu (jump A hu (Euler.weighted f))) :
    Bound u :=
  bound_of_vertical_boundary A hu k fun f => jump_boundary A hu _ (h f)

end ANNS.ChapterIII.Kazama.Suspension.Punctured

