module

public import Oka.ForsterCharts

/-! A countable frame cover on an arbitrary Stein space with bounded local embedding dimension and residue fibre dimensions. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Forster
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein AnalyticSpace ComplexStalk LocalRank SteinFactor
variable {X : AnalyticSpace} {M : SheafOfModules.{0} X.R} {n d : ℕ} {x : X}
variable {I : Type} [Fintype I] {V D : Opens (Coordinates.space I)}
variable {U Q : Opens X} {L : Opens V}

theorem cover (H : IsStein X.A) (m : Coherent X.R M)
    (D : ChartsLE X d) (N : BoundedBy M n) : Nonempty (FrameCover M n d) := by
  choose F h b l using local_frame H m D N
  obtain ⟨t,ht,he⟩ := countable_cover_nhds_of_sigmaCompact
    (f := fun x => ((F x).U : Set X)) (fun x => (F x).U.isOpen.mem_nhds (h x))
  refine ⟨⟨t,ht.to_subtype,fun i => F i.val,fun i => b i.val,fun i => l i.val,fun x => ?_⟩⟩
  obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp (show x ∈ ⋃ i ∈ t, ((F i).U : Set X) by
    rw [he]; trivial)
  exact ⟨⟨i,hi⟩,hx⟩
end Oka.Grauert.Forster
