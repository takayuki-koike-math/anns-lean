module

public import ANNS.ChapterIII.PointIdealEquiv

/-! # ANNS III.2.18. The coherent point ideal in every local dimension. -/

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

namespace Atlas

variable {A : Atlas X} {B : Atlas Y} {C : Atlas Z} {F : X → Y} {G : Y → Z}
    {x : X} {f g : X → ℂ}

variable {U V W : Opens X} {S : Set X}

theorem analytic_local (hc : IsClosed S)
    (h : ∀ x ∈ S, ∃ (U : Opens X), x ∈ U ∧ ∃ (m : ℕ) (f : Fin m → A.Ring U),
      ∀ y : U, y.val ∈ S ↔ ∀ i, (f i).val y = 0) :
    A.AnalyticSubset S := by
  intro x
  by_cases hx : x ∈ S
  · exact h x hx
  let U : Opens X := ⟨Sᶜ,hc.isOpen_compl⟩
  refine ⟨U,hx,1,fun _ ↦ 1,fun y ↦ ⟨fun hy ↦ (y.property hy).elim,fun ht ↦ ?_⟩⟩
  exact (one_ne_zero ((map_one (A.oka.ev y)).symm.trans (ht 0))).elim

theorem analytic_singleton [T1Space X] (A : Atlas X) (x : X) :
    A.AnalyticSubset {x} := by
  apply analytic_local isClosed_singleton
  intro z hz
  change z = x at hz
  subst z
  let a := A.chart x
  let U : Opens X := ⟨a.e.source,a.e.open_source⟩
  let f (i : Fin a.dim) := A.ofGood U (fun y ↦ a.e y i - a.e x i) fun y hy ↦
    AnalyticAt.sub (good_pi.mp (good_chart (A.admits_chart x) hy) i) analyticAt_const
  refine ⟨U,A.mem x,a.dim,f,fun y ↦ ?_⟩
  change y.val = x ↔ ∀ i, a.e y.val i - a.e x i = 0
  exact ⟨fun h i ↦ sub_eq_zero.mpr (by rw [h]),fun h ↦ a.e.injOn y.property (A.mem x)
    (funext fun i ↦ sub_eq_zero.mp (h i))⟩

theorem point_coherent [T1Space X] (A : Atlas X) (x : X) :
    Coherence.Coherent (A.vanish {x}) ∧ Coherence.Coherent (cokernel (A.pointIdeal x).ι) :=
  ⟨coherent_ideal (A.analytic_singleton x),coherent_quotient (A.analytic_singleton x)⟩


end Atlas

end ANNS.ChapterIII.ComplexGeometry
