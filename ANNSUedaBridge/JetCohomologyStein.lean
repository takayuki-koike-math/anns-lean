module

public import ANNSUedaBridge.JetCohomologyLeray

/-! # ANNS IV.2.28. Surjectivity on a common Stein basis and passage to the Godement quotient -/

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


open FormalModules.Vanishing FormalModules.Sequence
open Oka.Grauert Oka.Stein

variable {h : IsComplexSpace R} {T : StageSystem R} {U : Opens R.space}

/-- The same ambient Stein opens work for the entire system. This uses
the marked ideal directly, without replacing it by the radical. -/
abbrev good (h : IsComplexSpace R) (U : Opens R.space) :=
  SteinOpen (ThickModel.functions h) U

theorem basis (h : IsComplexSpace R) {x : R.space} (b : x ∈ U) :
    ∃ V : Opens R.space, V ≤ U ∧ x ∈ V ∧ good h V :=
  ThickModel.atlas h x U b

theorem vanishes (u : good h U) (k : Coherent M) : OpenAcyclic M U := by
  let _ := h.hausdorff
  let _ := h.countable
  let _ := ANNS.ChapterIII.ComplexGeometry.remark_2_30 h
  intro n
  exact Perfect.acyclic (ThickModel.thickening h) ((coherent_iff_oka _).mp k) u
    (n+1) (Nat.succ_pos n)

structure LocalConditions (h : IsComplexSpace R) (T : StageSystem R) : Prop where
  vanish : ∀ {B : Opens R.space}, good h B → ∀ n, OpenAcyclic (term T n) B
  onto : ∀ {B : Opens R.space}, good h B →
    ∀ n, Surjective ((down T (Nat.le_succ n)).val.app (op B))

theorem of_coherent (h : IsComplexSpace R) (k : ∀ i, Coherent (T.obj i))
    (e : ∀ n, Epi (down T (Nat.le_succ n))) : LocalConditions h T where
  vanish u n := vanishes u (k (op n))
  onto := by
    intro B u n
    have := e n
    let f := down T (Nat.le_succ n)
    have b := ker_coherent f (k (op (n+1))) (k (op n))
    exact open_lift (ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel f)
      inferInstance (e n)) (vanishes u b)

theorem epi_down (a : LocalConditions h T) (n : ℕ) : Epi (down T (Nat.le_succ n)) := by
  apply Oka.Transfer.epi_of_lifts
  intro B t y b
  obtain ⟨A,i,v,u⟩ := basis h b
  obtain ⟨s,e⟩ := a.onto u n (Coherence.cut _ i t)
  exact ⟨A,i,v,s,e⟩

theorem descend (a : LocalConditions h T) : LocalConditions h (residual T) where
  vanish u n := open_quotient (triple_exact _) (a.vanish u n) (loose_flabby _)
  onto := by
    intro B u n t
    have := epi_down a n
    obtain ⟨s,b⟩ := open_lift (triple_exact _) (a.vanish u n) t
    obtain ⟨y,e⟩ := loose_onto (down T (Nat.le_succ n)) B s
    refine ⟨(residue (term T (n+1))).val.app (op B) y,?_⟩
    exact (residue_apply (down T (Nat.le_succ n)) y).symm.trans
      ((congrArg ((residue (term T n)).val.app (op B)) e).trans b)

end JetCohomology
end ANNS.ChapterIV.SteinLimit
