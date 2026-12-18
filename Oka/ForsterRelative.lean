module

public import Oka.ForsterStalkGenerators

/-! Relative Forster theorem: an arbitrary tuple can be adjusted in the image of a coherent morphism, with a bound required only on the open locus of generation. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Forster
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein AnalyticSpace ComplexStalk LocalRank AnalyticDimension AnalyticSets
variable {X : AnalyticSpace} {M N L : SheafOfModules.{0} X.R} {n d k j : ℕ} {x : X}
variable {E F K Z : Set X} {I J : Type} [Fintype I] [Fintype J]
variable {U : Set X}

theorem adjust (H : IsStein X.A) (m : Coherent X.R M) (l : Coherent X.R L)
    (g : L ⟶ M) (a : EstimateOn M U k) (u : IsOpen U) (b : OntoOn g U)
    (t : Fin k → Sec M ⊤) :
    ∃ s : Fin k → Sec L ⊤, ∀ x ∈ U, SpansAt (fun i => t i + action g ⊤ (s i)) x := by
  induction k generalizing M with
  | zero =>
    exact ⟨fun _ => 0,fun x hx => spans_of_zero m _ (Nat.eq_zero_of_le_zero (a.1 x hx))⟩
  | succ k ih =>
    obtain ⟨s,e⟩ := adjust_one H m l g a u b (t 0)
    let r := fun _ : Unit => t 0 + action g ⊤ s
    let f := quotientMap r
    obtain ⟨w,h⟩ := ih (quotient_coherent m r) (g ≫ f) e (b.comp_epi f)
      (fun i => action f ⊤ (t i.succ))
    let z : Fin (k+1) → Sec L ⊤ := Fin.cons s w
    refine ⟨z,fun x hx => ?_⟩
    refine spans_of_tail _ _ (h x hx) ?_
    intro i
    change action f ⊤ (t i.succ + action g ⊤ (w i)) =
      action f ⊤ (t i.succ) + action (g ≫ f) ⊤ (w i)
    rw [map_add]
    rfl

theorem generate_on (H : IsStein X.A) (m : Coherent X.R M) (l : Coherent X.R L)
    (g : L ⟶ M) (a : EstimateOn M U k) (u : IsOpen U) (b : OntoOn g U) :
    ∃ s : Fin k → Sec L ⊤, ∀ x ∈ U, SpansAt (fun i => action g ⊤ (s i)) x := by
  obtain ⟨s,h⟩ := adjust H m l g a u b (fun _ => 0)
  exact ⟨s,by simpa only [zero_add] using h⟩

theorem relative_generators (H : IsStein X.A) (m : Coherent X.R M) (l : Coherent X.R L)
    (g : L ⟶ M) (a : EstimateOn M U k) (u : IsOpen U) (b : OntoOn g U)
    (z : ∀ x ∉ U, fibreMap g x = 0) (t : Fin k → Sec M ⊤)
    (p : ∀ x ∉ U, SpansAt t x) :
    ∃ s : Fin k → Sec L ⊤, Thickening.Generates M (fun i => t i + action g ⊤ (s i)) := by
  obtain ⟨s,h⟩ := adjust H m l g a u b t
  refine ⟨s,(spans_iff _).mpr ?_⟩
  intro x
  by_cases v : x ∈ U
  · exact h x v
  refine SpansAt.congr m (p x v) ?_
  intro i
  rw [fibreValue_add,fibreValue_action,z x v,LinearMap.zero_apply,add_zero]
end Oka.Grauert.Forster
