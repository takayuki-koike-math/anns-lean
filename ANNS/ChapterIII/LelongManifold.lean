module

public import ANNS.ChapterIII.LelongCharts

/-! # ANNS III.2.102. The local nontriviality assumption of Definition III.2.102 suffices, including disconnected open sets -/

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

open Plurisubharmonic Plurisubharmonic.LelongNumber
open Plurisubharmonic.PotentialCurrent (ClosedPositive)
open AnalyticGeometry.Integration.Lelong (CoeffCurrent)

variable {A : Atlas X} {B : Atlas Y} {C : Atlas Z} {F : X → Y} {G : Y → Z}
    {U V W : Opens X} {a b : Chart X} {x : X}
    {u v w : X → WithBot ℝ} {r s : X → ℝ}

theorem PshOn.valid_near (hp : A.PshOn u U) (hx : x ∈ U)
    (hs : ∃ y ∈ connectedComponentIn (U : Set X) x,u y ≠ ⊥) :
    ∃ V : Opens X,x ∈ V ∧ V ≤ U ∧ Potential.Valid A V u := by
  let T := {z | u z ≠ ⊥}
  have hd : connectedComponentIn (U : Set X) x ⊆ interior (closure T) := by
    have h := connectedComponentIn_subset (U : Set X) x
    obtain ⟨y,hy,he⟩ := hs
    refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset isOpen_interior
      ⟨y,hy,hp.closure_inside U.isOpen (h hy) (subset_closure he)⟩ ?_
    rintro z ⟨hz,hz'⟩
    exact hp.closure_inside U.isOpen (h hz') (closure_minimal interior_subset isClosed_closure hz)
  exact ⟨⟨(U : Set X) ∩ interior (closure T),U.isOpen.inter isOpen_interior⟩,
    ⟨hx,hd (mem_connectedComponentIn hx)⟩,inter_subset_left,
    fun y hy ↦ hp y hy.1,fun _ hy ↦ interior_subset hy.2⟩

theorem definition_2_102 (hn : 0 < n) (h : A.Pure n) (hp : A.PshOn u U)
    (hx : x ∈ U) (hs : ∃ y ∈ connectedComponentIn (U : Set X) x,u y ≠ ⊥)
    (ha : A.Admits a) (hy : x ∈ a.e.source) :
    IsGreatest (rates (u ∘ a.e.symm) (a.e x)) (A.lelong u x) ∧
      A.lelong u x = sSup (rates (u ∘ a.e.symm) (a.e x)) := by
  obtain ⟨V,hx',_,hv⟩ := hp.valid_near hx hs
  have hd : a.dim = n := (dim_eq ha hy).symm.trans (h x)
  let _ : NeZero a.dim := ⟨hd.symm ▸ hn.ne'⟩
  rw [lelong_chart ha hy]
  exact ⟨((hv.local ha).valid (mem_coords hy hx')).greatest,rfl⟩

theorem lelong_pole (h : A.Pure n) (hn : 0 < n) (hp : Potential.Valid A U u)
    (hx : x ∈ U) (hc : 0 < A.lelong u x) : u x = ⊥ := by
  let a := A.chart x
  let _ : NeZero a.dim := ⟨fun e ↦ hn.ne' ((h x).symm.trans e)⟩
  have ht := (hp.local (A.admits_chart x)).valid (mem_coords (A.mem x) hx)
  have he := LelongNumber.pole ht hc
  rwa [Function.comp_apply,(A.chart x).e.left_inv (A.mem x)] at he

theorem lelong_upper (h : A.Pure n) (hn : 0 < n) (hp : Potential.Valid A U u)
    (hx : x ∈ U) : UpperSemicontinuousAt (A.lelong u) x := by
  let a := A.chart x
  let _ : NeZero a.dim := ⟨fun e ↦ hn.ne' ((h x).symm.trans e)⟩
  have ht := (hp.local (A.admits_chart x)).valid (mem_coords (A.mem x) hx)
  intro c hc
  filter_upwards [a.e.open_source.mem_nhds (A.mem x),
    (a.e.continuousAt (A.mem x)).eventually (LelongNumber.upper ht c hc)] with y hy hy'
  rwa [lelong_chart (A.admits_chart x) hy]

end Atlas
end ANNS.ChapterIII.ComplexGeometry
