module

public import ANNSUedaBridge.FormalTensorIntersections
public import Oka.SubspaceWindow

/-! # ANNS IV.2.19. Passing from commutative stalk matrices to Oka's finite presentation criterion -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open scoped Classical
namespace FormalPrinciple.Change

variable {R : LocRingSpC} {J D : DefiningIdeal R} {C : Set R.space} {U V : Opens C}
    {x : R.space} {m n : ℕ} {A B : Opens R.space} {p : J.base}

open ModuleTower
namespace FormalSpace.Completed
open JetStage

variable {M N P : Sh R} {L : Type}

namespace Division
open Oka.Grauert Oka.Stein
variable {I K T : Type} [Fintype I] [Fintype K] [Fintype T]

theorem generates {s : I → Coherence.Sec M B} (e : Spans M s) :
    Oka.Stein.Thickening.Generates M s := by
  intro W i t x b
  obtain ⟨V,j,k,v,a,f⟩ := (spans_iff_local s).mp e W i t x b
  exact ⟨V,j,v,(Submodule.mem_span_range_iff_exists_fun _).mpr ⟨a,f⟩⟩

theorem Presents.relators {s : I → Coherence.Sec M B} {r : K → I → Fun R B}
    (e : Presents s r) : Oka.Grauert.LocalRank.Relators (M:=M) s le_rfl r := by
  constructor
  · intro k
    apply sec_ext (M:=M) (B:=B)
    intro x b
    change atGerm M b (∑ i, r k i • Coherence.cut M le_rfl (s i)) = atGerm M b 0
    rw [atGerm_sum_cut,map_zero]
    exact (e x b).ge (Submodule.subset_span (mem_range_self k))
  · intro W j a w x b
    have z : equation (j b) s (coord b a) = 0 := by
      rw [← atGerm_sum_cut]
      exact (congrArg (atGerm M b)
        (show (∑ i, a i • Coherence.cut M j (s i)) = 0 from w)).trans (map_zero _)
    have v : coord b a ∈ Submodule.span (LocalRing R x) (Set.range (cols b (cutCols j r))) := by
      rw [cols_cut,← e]
      exact z
    obtain ⟨T,k,t,d,c⟩ := local_coordinates b a (cutCols j r) v
    refine ⟨T,k,t,d,fun i => ?_⟩
    refine Eq.trans (Finset.sum_congr rfl fun l _ => ?_) (c i)
    exact congrArg (d l * ·) (Oka.Transfer.rr (R:=ComplexGeometry.structureSheaf R) k j (r l i)).symm

def LocallyPresented (M : Sh R) : Prop :=
  ∀ x : R.space, ∃ (U : Opens R.space), x ∈ U ∧ ∃ (I K : Type)
    (_ : Fintype I) (_ : Fintype K) (s : I → Coherence.Sec M U) (r : K → I → Fun R U),
      Spans M s ∧ Presents s r

theorem LocallyPresented.oka (a : LocallyPresented M) :
    Oka.Grauert.Restriction.Presented M := by
  intro x
  obtain ⟨U,b,I,K,t,u,s,r,h,k⟩ := a x
  exact ⟨U,U,le_rfl,b,I,K,t,u,s,r,generates h,k.relators⟩

theorem LocallyPresented.coherent (a : LocallyPresented M)
    (e : CoherentRing (ComplexGeometry.structureSheaf R)) : Coherent M :=
  (coherent_iff_oka _).mpr (a.oka.coherent ((coherent_iff_oka _).mp e))


end Division

end FormalSpace.Completed
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
