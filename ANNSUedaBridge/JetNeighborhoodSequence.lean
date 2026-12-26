module

public import ANNSUedaBridge.JetNeighborhoodCofinal

/-! # ANNS IV.2.27, IV.2.30. Existence of a countable cofinal shrinking sequence of finite Stein families -/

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


open Along

def asStage (m : Coherent M) (D : ChartFamily h J) :
    Along.Stage (X:=R.space.toTopCat) J.support ((additive R).obj M) :=
  ⟨D.index,D.finite,D.sets,D.data.covers,onUnion m D.data⟩

theorem locally_leray (h : IsComplexSpace R) (k : IsCompact J.support)
    (m : Coherent M) :
    Along.definition_3_111 (X:=R.space.toTopCat) J.support ((additive R).obj M) := by
  intro ι _ B a
  obtain ⟨D,r⟩ := refine_center h k a
  exact ⟨D.index,D.finite,D.sets,D.data.covers,r,onUnion m D.data⟩

theorem next_family (k : IsCompact J.support) (m : Coherent M) (D : ChartFamily h J)
    (W : Opens R.space) (w : J.support ⊆ W) :
    ∃ E : ChartFamily h J, Along.Smaller (asStage m E) (asStage m D) ∧ E.area ≤ W := by
  let _ := h.hausdorff
  let _ := ANNS.ChapterIII.ComplexGeometry.remark_2_30 h
  obtain ⟨T,⟨a,b,r,s⟩,t⟩ := Along.smaller_stage (X:=R.space.toTopCat) k
    (locally_leray h k m) (asStage m D) W w
  obtain ⟨E,⟨u⟩⟩ := refine_center h k T.covers
  have p : closure (E.area : Set R.space) ⊆ closure (T.area : Set R.space) :=
    closure_mono (Along.union_le u)
  refine ⟨E,⟨a.of_isClosed_subset isClosed_closure p,p.trans b,r.comp u,?_⟩,
    (Along.union_le u).trans t⟩
  intro i
  have l : closure (E.sets i : Set R.space) ⊆ closure (T.family (u.index i) : Set R.space) :=
    closure_mono (u.le i)
  exact ⟨(s _).1.of_isClosed_subset isClosed_closure l,l.trans (s _).2⟩

theorem cofinal_sequence (h : IsComplexSpace R) (k : IsCompact J.support)
    (m : Coherent M) :
    ∃ D : ℕ → ChartFamily h J, CofinalAreas D ∧
      (∀ n, Along.Smaller (asStage m (D (n+1))) (asStage m (D n))) ∧
      Antitone (fun n => (D n).area) := by
  let _ := h.hausdorff
  let _ := h.countable
  let _ := ANNS.ChapterIII.ComplexGeometry.remark_2_30 h
  let _ : MetricSpace R.space := TopologicalSpace.metrizableSpaceMetric R.space
  let W : ℕ → Opens R.space := fun n =>
    ⟨Metric.thickening (1 / ((n:ℝ)+1)) J.support, Metric.isOpen_thickening⟩
  have hw : ∀ n, J.support ⊆ W n := fun n =>
    Metric.self_subset_thickening (by positivity) _
  choose f a b using fun (n : ℕ) (P : ChartFamily h J) => next_family k m P (W n) (hw n)
  obtain ⟨P,_⟩ := family_inside h k (⊤ : Opens R.space) (fun _ _ => trivial)
  let D : ℕ → ChartFamily h J := Nat.rec P f
  have t (n : ℕ) : Along.Smaller (asStage m (D (n+1))) (asStage m (D n)) := a n (D n)
  refine ⟨D,?_,t,antitone_nat_of_succ_le (fun n => Along.smaller_le (t n))⟩
  intro U u
  obtain ⟨δ,p,e⟩ := k.exists_thickening_subset_open U.isOpen u
  obtain ⟨n,c⟩ := exists_nat_one_div_lt p
  exact ⟨n+1,(b n (D n)).trans ((Metric.thickening_mono c.le J.support).trans e)⟩

end JetCohomology
end ANNS.ChapterIV.SteinLimit
