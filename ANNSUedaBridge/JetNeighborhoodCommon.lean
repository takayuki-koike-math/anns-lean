module

public import ANNSUedaBridge.JetNeighborhoodHomeo

/-! # ANNS IV.2.27, IV.2.30. Continuous transitions for inclusion of neighborhoods regardless of the covers -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Filter Topology
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open ANNS.ChapterIV.JetTopology
open FormalPrinciple.Change

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option Elab.async false

open Intrinsic JetStage
open FormalSpace.Completed ModuleTower Cartier.Pullback
open CategoryTheory.Limits
open FormalModules ANNS.ChapterIV
namespace JetCohomology

open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
variable {X Y : TopCat.{0}} {ι : Type} {R : LocRingSpC} {M N : Sh R}
open FormalSpace
variable {J : DefiningIdeal R} {P : Sh R} {m n : ℕ}
attribute [local instance] centerModule jetModule formalModule
open Oka.Grauert.Serre
variable {κ : Type} {U : ι → Opens R.space}
open ANNS.ChapterIII.SectionTopology
open scoped ANNS.ChapterIII.SectionTopology.Cech
open Oka.Grauert Oka.Transfer
attribute [local instance] stageScalar stageTopology stageAdd
variable {h : IsComplexSpace R} {V : κ → Opens R.space}


namespace ChartFamily

abbrev area (P : ChartFamily h J) : Opens R.space := iSup P.sets

variable (P Q : ChartFamily h J)

def common : ChartFamily h J where
  index := P.index × Q.index
  finite := inferInstance
  sets i := P.sets i.1 ⊓ Q.sets i.2
  data := by
    let _ := h.hausdorff
    constructor
    · intro x a
      obtain ⟨i,b⟩ := Opens.mem_iSup.mp (P.data.covers a)
      obtain ⟨j,c⟩ := Opens.mem_iSup.mp (Q.data.covers a)
      exact Opens.mem_iSup.mpr ⟨(i,j),b,c⟩
    · exact fun i => (P.data.stein i.1).inter (Q.data.stein i.2)

def left : Refinement (X:=R.space.toTopCat) P.sets (P.common Q).sets :=
  ⟨Prod.fst,fun _ => inf_le_left⟩

def right : Refinement (X:=R.space.toTopCat) Q.sets (P.common Q).sets :=
  ⟨Prod.snd,fun _ => inf_le_right⟩

theorem area_common (d : Q.area ≤ P.area) : (P.common Q).area = Q.area := by
  apply le_antisymm (Along.union_le (P.right Q))
  intro x a
  obtain ⟨i,b⟩ := Opens.mem_iSup.mp (d a)
  obtain ⟨j,c⟩ := Opens.mem_iSup.mp a
  exact Opens.mem_iSup.mpr ⟨(i,j),b,c⟩

def transition (d : Q.area ≤ P.area) (m : Coherent M) (q : ℕ) :
    stageGroup m q P →L[ℂ] stageGroup m q Q :=
  (sameUnion m q (P.right Q) (P.area_common Q d)).symm.toContinuousLinearMap.comp
    (changeChart m q (P.left Q))

theorem transition_leg (d : Q.area ≤ P.area) (m : Coherent M) (q : ℕ)
    (x : stageGroup m q P) :
    stageMap m q Q (P.transition Q d m q x) = stageMap m q P x := by
  let W := P.common Q
  let e := sameUnion m q (P.right Q) (P.area_common Q d)
  let y := changeChart m q (P.left Q) x
  have t : stageMap m q W (e (e.symm y)) = stageMap m q Q (e.symm y) :=
    leg_refine m Q.data W.data q (P.right Q) _
  rw [ContinuousLinearEquiv.apply_symm_apply] at t
  exact t.symm.trans (leg_refine m P.data W.data q (P.left Q) x)

end ChartFamily

end JetCohomology
end ANNS.ChapterIV.SteinLimit
