module

public import ANNS.ChapterIII.SectionFrame

/-! # III.2.166. The constructed topology is the quotient topology of every local presentation -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1140000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.SectionTopology

open Oka Oka.Grauert Oka.Stein Oka.Transfer Oka.AnalyticSheaf
open Oka.Grauert.AnalyticSpace Oka.Grauert.Cut
open Set Filter
open scoped Topology
variable {X Y Z : AnalyticSpace} {M N : SheafOfModules.{0} X.R}
variable {U V W : Opens X} {I J : Type} [Fintype I] [Fintype J]
open scoped Oka.Grauert.Cut.Charts

namespace Presentation

variable (P : Presentation M U)

def singleton : Cover M U where
  I := Unit
  A _ := U
  le _ := le_rfl
  covers _ h := ⟨(),h⟩
  model _ := P

theorem singleton_top : P.singleton.H.t = P.H.t := by
  apply le_antisymm
  · apply (@continuous_id_iff_le (Sec M U) P.singleton.H.t P.H.t).mp
    rw [show (id : Sec M U → Sec M U) = rst M le_rfl from funext fun x ↦ (rst_id M x).symm]
    exact P.singleton.project ()
  · apply (@continuous_id_iff_le (Sec M U) P.H.t P.singleton.H.t).mp
    let _ : ∀ i, TopologicalSpace (Sec M (P.singleton.A i)) := fun i ↦ (P.singleton.model i).H.t
    have h : @Topology.IsEmbedding (Sec M U) P.singleton.E P.singleton.H.t _ P.singleton.view :=
      P.singleton.embedding
    refine (@Topology.IsEmbedding.continuous_iff (Sec M U) (Sec M U) P.singleton.E
      id P.singleton.view P.H.t P.singleton.H.t _ h).mpr ?_
    let _ := P.H.t
    have e : (P.singleton.view ∘ id) = (fun s : Sec M U ↦ fun _ : Unit ↦ s) :=
      funext fun _ ↦ funext fun _ ↦ rst_id M _
    rw [e]
    exact continuous_pi fun _ ↦ continuous_id

theorem eq (D : Cover M U) : D.H.t = P.H.t :=
  (D.independent P.singleton).trans P.singleton_top

theorem quotient_map (D : Cover M U) :
    let _ := D.H.t
    Topology.IsQuotientMap P.project := by
  change @Topology.IsQuotientMap P.E (Sec M U) _ D.H.t P.project
  rw [P.eq D]
  exact P.isQuotient

end Presentation

end ANNS.ChapterIII.SectionTopology

