module

public import Oka.CurveSelectRegular
public import Oka.CurveDomains

/-! A one-coordinate patch gives a curve chart with scalar coordinate, on the same underlying function sheaf. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka Oka.Grauert Oka.Transfer Oka.Stein Oka.AnalyticSheaf
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.CurveSelection
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 121000
open AnalyticSpace AnalyticDimension AnalyticSets Constructible
open scoped ENat Topology
variable {X Y Z W : AnalyticSpace} {E F K S T : Set X} {p : X} {U : Opens X}
variable {d n : ℕ} {f : X ⟶ Y} (H : IsStein X.A)

def scalarChart {Y : Type} [TopologicalSpace Y] {B : Functions Y}
    (c : Coordinate.Patch B (Fin 1)) : Curve.Coordinate B := by
  let e := ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ
  have o : IsOpenMap (e ∘ c.t) := e.toHomeomorph.isOpenMap.comp c.opened
  refine ⟨e ∘ c.t,⟨e.toHomeomorph.isEmbedding.comp c.model.embedding,
    fun p => Curve.locally_analytic o.isOpen_range _ (mem_range_self p),?_,?_⟩,o⟩
  · intro V g h
    exact c.model.pull V (g ∘ e) (fun x t =>
      (show AnalyticAt ℂ g (e (c.t x)) from h x t).comp (e.analyticAt (c.t x)))
  · intro p V hp a
    obtain ⟨g,h,r⟩ := c.model.localRep p V hp a
    refine ⟨g ∘ e.symm,?_,?_⟩
    · exact (show AnalyticAt ℂ g (e.symm (e (c.t p))) by rwa [e.symm_apply_apply]).comp
        (e.symm.analyticAt _)
    filter_upwards [r] with y t b
    rw [t b,Function.comp_apply,Function.comp_apply,e.symm_apply_apply]

theorem NormalPoint.scalar (h : NormalPoint X p) (a : p ∈ U) :
    ∃ D : Opens X, p ∈ D ∧ D ≤ U ∧ Nonempty (Curve.Coordinate (onOpen X.A D)) := by
  obtain ⟨D,w,e,⟨t⟩⟩ := h.chart a
  exact ⟨D,w,e,⟨scalarChart t⟩⟩
end Oka.Grauert.AnalyticSpace.CurveSelection
