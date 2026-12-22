module

public import ANNSUedaBridge.JetFrameStable

/-! # ANNS IV.6.7. A compatible tower of frames and formal triviality. -/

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
namespace JetSection

/-- Dependent recursion over the orders, keeping a prescribed starting frame. -/
theorem compatible_of_next (Q : ∀ n, P.JetSection C n → Prop)
    (step : ∀ n (s : P.JetSection C n), Q n s →
      ∃ t : P.JetSection C (n+1), Q (n+1) t ∧ t.cut (Nat.le_succ n) = s)
    (s : P.JetSection C 0) (hs : Q 0 s) :
    ∃ a : P.CompatibleSections C, a.jet 0 = s ∧ ∀ n, Q n (a.jet n) := by
  let F n := {s : P.JetSection C n // Q n s}
  let nextJet (n : ℕ) (x : F n) : F (n+1) := ⟨(step n x.val x.property).choose,
    (step n x.val x.property).choose_spec.1⟩
  let a : ∀ n, F n := Nat.rec ⟨s,hs⟩ nextJet
  have hn (n : ℕ) : (a (n+1)).val.cut (Nat.le_succ n) = (a n).val :=
    (step n (a n).val (a n).property).choose_spec.2
  have he (m n : ℕ) (h : m ≤ n) : (a n).val.cut h = (a m).val := by
    induction h with
    | refl => exact cut_refl _
    | @step n h ih => rw [← cut_comp _ (Nat.le_succ n) h,hn,ih]
  refine ⟨⟨fun n => (a n).val,?_⟩,rfl,fun n => (a n).property⟩
  exact fun m n h i => congrArg (fun t => t.part i) (he m n h)

end JetSection

theorem trivial_of_finite (hc : C ⊆ ⋃ i,U i)
    (hf : ∀ m, FiniteDimensional ℂ (Space C m)) :
    (∀ n,P.JetTrivial C n) ↔ P.formalClass hc = 1 := by
  constructor
  · intro ht
    obtain ⟨s,hs⟩ := JetSection.persistent_zero hc ht (hf 0)
    obtain ⟨a,_,h⟩ := JetSection.compatible_of_next (fun _ t => t.Persistent)
      (fun _ => JetSection.persistent_next hc ht hf) s hs
    exact (P.lemma_6_6 hc).mpr ⟨a,(a.jet 0).nonvanishing (h 0).1⟩
  intro h
  obtain ⟨s⟩ := (P.formal_iff hc).mp h
  exact fun n => ⟨s.sections.jet n,s.generates n⟩

/-- IV.6.7 (i) ↔ (ii) for a compact reduced curve with unitary flat normal bundle.
The line P itself is arbitrary. -/
theorem proposition_6_7 [T2Space X] (hr : ReducedAnalyticCurve C) (hk : IsCompact C)
    {K : Type} {Ω : Set X} {A : System C K Ω} (ha : A.Order 1)
    (P : Line U) (hc : C ⊆ ⋃ i,U i) :
    (∀ n,P.JetTrivial C n) ↔ P.formalClass hc = 1 :=
  trivial_of_finite hc (GlobalJet.finite hr hk ha)

end Line

end
end ANNS.ChapterIV.SmoothCurve
