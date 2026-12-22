module

public import ANNSUedaBridge.JetFrameTower

/-! # ANNS IV.6.7. When can every given frame be lifted? -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry Ueda.Formal TopologicalSpace
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}

namespace Line
open GlobalJet
variable {m n k : ℕ} {J : Type} {U : J → Set X} {P : Line U}

def FrameLift (P : Line U) (C : Set X) (n : ℕ) :=
  ∀ s : P.JetSection C n, s.Generates →
    ∃ t : P.JetSection C (n+1), t.Generates ∧ t.cut (Nat.le_succ n) = s

/-- The restriction H⁰(O*) at the next order to H⁰(O*) at the current order. -/
def unitRestriction (C : Set X) (n : ℕ) : (Space C (n+1))ˣ →* (Space C n)ˣ :=
  Units.map (truncate C (Nat.le_succ n) ⊤).toMonoidHom

theorem frameLift_iff (hc : C ⊆ ⋃ i,U i) (ht : P.JetTrivial C (n+1)) :
    P.FrameLift C n ↔ Surjective (unitRestriction C n) := by
  obtain ⟨t,ht⟩ := ht
  let h := Nat.le_succ n
  have hs := t.cut_generates h ht
  constructor
  · intro e u
    obtain ⟨a,ha,he⟩ := e _ ((t.cut h).twist_generates hs u.isUnit)
    obtain ⟨v,hv,hv'⟩ := t.transitive hc ht a ha
    rw [← hv',JetSection.cut_twist] at he
    exact ⟨hv.unit,Units.ext ((t.cut h).free hc hs he)⟩
  intro e s hs'
  obtain ⟨u,hu,he⟩ := (t.cut h).transitive hc hs s hs'
  obtain ⟨v,hv⟩ := e hu.unit
  have hd : down C h v.val = u := congrArg Units.val hv
  refine ⟨t.twist v.val,t.twist_generates ht v.isUnit,?_⟩
  rw [JetSection.cut_twist,hd,he]

def EveryFrameLifts (P : Line U) (C : Set X) :=
  (∀ n, P.JetTrivial C n) ∧ ∀ n, P.FrameLift C n

theorem EveryFrameLifts.formal (h : P.EveryFrameLifts C) (hc : C ⊆ ⋃ i,U i) :
    P.formalClass hc = 1 := by
  obtain ⟨s,hs⟩ := h.1 0
  obtain ⟨a,_,ha⟩ := JetSection.compatible_of_next (fun _ t => t.Generates) h.2 s hs
  exact (P.lemma_6_6 hc).mpr ⟨a,(a.jet 0).nonvanishing (ha 0)⟩

/-- Last assertion of IV.6.7. No finiteness or compactness is needed here. -/
theorem everyFrameLifts_iff (hc : C ⊆ ⋃ i,U i) (h : P.formalClass hc = 1) :
    P.EveryFrameLifts C ↔ ∀ n, Surjective (unitRestriction C n) := by
  obtain ⟨s⟩ := (P.formal_iff hc).mp h
  have ht : ∀ n, P.JetTrivial C n := fun n => ⟨s.sections.jet n,s.generates n⟩
  exact ⟨fun e n => (frameLift_iff hc (ht (n+1))).mp (e.2 n),
    fun e => ⟨ht,fun n => (frameLift_iff hc (ht (n+1))).mpr (e n)⟩⟩

end Line

end
end ANNS.ChapterIV.SmoothCurve
