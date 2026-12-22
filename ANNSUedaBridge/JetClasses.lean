module

public import ANNSUedaBridge.JetLiftReduced
public import ANNSUedaBridge.NeighborhoodPicRestriction

/-! # ANNS IV.8.4–5. The three classes, the first failing order and the kernel of (305). -/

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

variable {J K : Type} {Ω Ψ : Set X} {m n : ℕ}
variable {A : System C J Ω} {B : System C K Ψ}
namespace System

variable [T2Space X] (A) (h : interior C = ∅)

/-- IV.8.4 for the chosen comparison, with the first nontrivial thickening indexed by m. -/
def FirstFailure (m : ℕ) :=
  0 < m ∧ (∀ n < m, (A.ueda h).JetTrivial C n) ∧ ¬ (A.ueda h).JetTrivial C m

def Alpha := (A.ueda h).formalClass A.covers ≠ 1
def Beta := (A.ueda h).TrivialNear C
def Gamma := (A.ueda h).formalClass A.covers = 1 ∧ ¬ (A.ueda h).TrivialNear C

theorem trichotomy : A.Alpha h ∨ A.Beta h ∨ A.Gamma h := by
  by_cases hf : (A.ueda h).formalClass A.covers = 1
  · by_cases hp : (A.ueda h).TrivialNear C
    · exact .inr (.inl hp)
    exact .inr (.inr ⟨hf,hp⟩)
  exact .inl hf

theorem disjoint_classes :
    (A.Alpha h → ¬ A.Beta h ∧ ¬ A.Gamma h) ∧ (A.Beta h → ¬ A.Gamma h) :=
  ⟨fun ha => ⟨fun hb => ha ((A.ueda h).formal_of_trivial A.covers hb),
    fun hg => ha hg.1⟩,fun hb hg => hg.2 hb⟩

open AnalyticPicard
def analyticClass := (Atlas.ofLine (A.ueda h) A.covers).classOf

theorem gamma_iff_kernel : A.Gamma h ↔
    A.analyticClass h ∈ (rho C).ker ∧ A.analyticClass h ≠ 1 := by
  have e : A.analyticClass h = 1 ↔ (A.ueda h).TrivialNear C :=
    (Atlas.ofLine (A.ueda h) A.covers).class_eq_one
  exact and_congr Iff.rfl e.not.symm

theorem gamma_not_fplb (hg : A.Gamma h) : ¬ Line.FPLB C :=
  fun f => hg.2 (f _ _ hg.1)

theorem not_gamma_of_fplb (hf : Line.FPLB C) : ¬ A.Gamma h :=
  fun hg => A.gamma_not_fplb h hg hf

variable {A}
variable (hr : ReducedAnalyticCurve C) (hc : IsCompact C) (ha : A.Order 1)
include hr hc ha

theorem firstFailure_iff (m : ℕ) : A.FirstFailure h m ↔
    0 < m ∧ A.Attains m ∧ ¬ A.Attains (m+1) := by
  unfold FirstFailure
  simp only [reduced_lemma_8_3 hr hc h ha]
  constructor
  · rintro ⟨hm,he,hf⟩
    cases m with
    | zero => exact False.elim (by omega)
    | succ m => exact ⟨hm,he m (Nat.lt_succ_self m),hf⟩
  rintro ⟨hm,⟨K,Ψ,B,ι,he,hb⟩,hf⟩
  exact ⟨hm,fun _ hn => ⟨K,Ψ,B,ι,he,hb.mono hn⟩,hf⟩

theorem alpha_iff_first : A.Alpha h ↔ ∃ m, A.FirstFailure h m := by
  classical
  unfold Alpha
  rw [ne_eq,← Line.proposition_6_7 hr hc ha]
  constructor
  · intro hn
    have he := not_forall.mp hn
    have h0 : (A.ueda h).JetTrivial C 0 := ⟨centerFrame h ha,centerFrame_generates h ha⟩
    exact ⟨Nat.find he,Nat.pos_of_ne_zero (fun e => Nat.find_spec he (e.symm ▸ h0)),
      fun _ hlt => not_not.mp (Nat.find_min he hlt),Nat.find_spec he⟩
  rintro ⟨m,_,_,hm⟩ H
  exact hm (H m)

end System

end
end ANNS.ChapterIV.SmoothCurve
