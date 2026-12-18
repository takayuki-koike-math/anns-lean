module

public import Oka.CoordinateStalk

/-! Actual coordinate differences as global sections on a chart. The list has the dimension of the chart and isolates its centre. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Coordinate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing RingTheory.Sequence
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {I : Type} [Fintype I] {p : Y} {U V : Opens Y}
variable (c : Patch B I)

variable (p : Y)

def differenceAt (i : I) : B.Global :=
  (c.model.pull ⊤ (fun z => z i - c.t p i)
    (fun _ _ => (analytic_coord i _).sub analyticAt_const)).choose

theorem value (i : I) (y : Y) :
    B.val (differenceAt c p i) y = c.t y i - c.t p i :=
  (c.model.pull ⊤ (fun z => z i - c.t p i)
    (fun _ _ => (analytic_coord i _).sub analyticAt_const)).choose_spec ⟨y,trivial⟩

theorem germ_difference (i : I) :
    stalkEquiv c p (global B.R p (differenceAt c p i)) = variableAt i := by
  unfold global
  rw [stalk_germ]
  have h : AnalyticAt ℂ (fun z : Space I => z i - c.t p i) (c.t p) :=
    (analytic_coord i _).sub analyticAt_const
  refine ((represents c _ _ h).mpr (Eventually.of_forall (fun y _ => value c p i y))).trans ?_
  apply Subtype.ext
  exact Germ.coe_eq.mpr (Eventually.of_forall fun z =>
    show (z + c.t p) i - c.t p i = z i from add_sub_cancel_right _ _)

def params : List B.Global := (Finset.univ : Finset I).toList.map (differenceAt c p)

theorem length : (params c p).length = Fintype.card I := by
  rw [params,List.length_map,Finset.length_toList,Finset.card_univ]

theorem zero_set : Adic.Only (unthick B) (params c p) p := by
  intro y hy
  apply c.model.embedding.injective
  funext i
  apply sub_eq_zero.mp
  rw [← value]
  exact hy (differenceAt c p i) (List.mem_map_of_mem
    (Finset.mem_toList.mpr (Finset.mem_univ i)))

theorem image_list :
    ((params c p).map (global B.R p)).map (stalkEquiv c p).toRingHom =
      (Finset.univ : Finset I).toList.map variableAt := by
  rw [params,List.map_map,List.map_map]
  exact congrArg (fun f => (Finset.univ : Finset I).toList.map f) (funext (germ_difference c p))
end Oka.Grauert.Coordinate
