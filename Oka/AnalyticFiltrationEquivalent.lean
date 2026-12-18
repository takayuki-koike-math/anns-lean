module

public import Oka.AnalyticFiltrationCriterion

/-! A constructible function is precisely one that is locally constant on the consecutive differences of an analytic filtration. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.AnalyticFiltration
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 250000
open Transfer Stein AnalyticSheaf AnalyticSpace AnalyticSets AnalyticDimension FibreDimension
open scoped ENat
variable {X Y Z W : AnalyticSpace} {E F L K S T : Set X} {D U : Set Y}
variable {f : X ⟶ Y} {n d q : ℕ}
variable {α β : Type} {H : X → α} {G : X → β}
variable {x : X} {m : ℕ}

theorem adapted_iff (P : AnalyticFiltration X) :
    P.Adapted H ↔ ∀ n, IsLocallyConstant (fun x : P.layer n => H x.val) := by
  refine ⟨fun a => a.locally_constant,?_⟩
  intro t n x hx
  have k := (IsLocallyConstant.iff_eventually_eq _).mp (t n) (⟨x,hx⟩ : P.layer n)
  rw [Topology.IsEmbedding.subtypeVal.isInducing.nhds_eq_comap,Filter.eventually_comap] at k
  filter_upwards [k,(P.analytic (n+1)).closed.isOpen_compl.mem_nhds hx.2] with z w e u
  exact w ⟨z,u,e⟩ rfl

theorem criterion :
    Constructible.Stratified X H ↔ ∃ P : AnalyticFiltration X,
      ∀ n, IsLocallyConstant (fun x : P.layer n => H x.val) :=
  stratified_iff.trans (exists_congr fun P => P.adapted_iff)
end Oka.Grauert.AnalyticSpace.AnalyticFiltration
