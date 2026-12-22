module

public import ANNS.ChapterIII.TwoChartTransport

/-! # ANNS III.2.178. Simple connectivity of the union -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open Set Function Topology unitInterval
open scoped Classical

namespace ANNS.ChapterIII.TwoCharts

open ANNS.AlgebraicTopology ANNS.AlgebraicTopology.Cell


variable {X G ι : Type*} [TopologicalSpace X] [Group G] {a b c : I}
    {w v : (I → X) → G} {p : I → X} {U : ι → Set X}


theorem simply_connected [PathConnectedSpace X] {S T : Set X}
    [SimplyConnectedSpace S] [SimplyConnectedSpace T] (hs : IsOpen S) (ht : IsOpen T)
    (hc : S ∪ T = univ) (h : IsPathConnected (S ∩ T)) :
    SimplyConnectedSpace X := by
  refine simply_connected_iff_loops_nullhomotopic.mpr ⟨inferInstance,?_⟩
  intro x p
  obtain ⟨s,h₀⟩ := paths_from x
  obtain ⟨d,hd⟩ := primitive_union (flat_readPath s (MonoidHom.id (Pi1 X x))) hs ht hc h
  have e := hd p p.continuous
  rw [p.source,p.target,readPath_loop s h₀,MonoidHom.id_apply,mul_one] at e
  have eq : loopClass p = loopClass (Path.refl x) := mul_right_cancel (e.trans (one_mul _).symm)
  exact Quotient.exact (congrArg (fun a : Pi1 X x => a.unop.asHom) eq)

end ANNS.ChapterIII.TwoCharts
