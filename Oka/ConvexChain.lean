module

public import Oka.ConvexTelescope

/-! Approximation along an increasing chain of windows with changing local analytic images. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Convexity
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {A : Functions X} {B : Functions Y} {C : Functions Z}
variable {U V W : Opens X} {K L : Set X} {x : X} {I : Type} [Fintype I]

structure Chain (A : Functions X) where
  U : ℕ → Opens X
  P : ℕ → Window A
  sub : ∀ n, (P n).outer ≤ U n
  reach : ∀ n, (P n).Reach (U (n+1))
  link : ∀ n, (P n).outer ≤ (P (n+1)).inner
  cover : ∀ x, ∃ n, x ∈ (P n).inner

namespace Chain
variable (E : Chain A)

theorem weights {r : ℝ} (hr : 0 < r) :
    ∃ ε : ℕ → ℝ, ε 0 * 2 = r ∧ (∀ n, 0 < ε n) ∧
    ∀ d : ℕ → X → ℂ, (∀ n, (E.P n).Lift (d n) (ε n)) →
      ∀ m n, (E.P n).Lift (d (m+n)) (ε n * (1/2:ℝ)^m) := by
  choose C hC hc using fun n => (E.P n).transfer (E.P (n+1)) (E.link n)
  let ε : ℕ → ℝ := Nat.rec (r/2) (fun n a => a / 2 / C n)
  have he (n) : 0 < ε n := by
    induction n with
    | zero => exact half_pos hr
    | succ n ih => exact div_pos (half_pos ih) (hC n)
  refine ⟨ε,div_mul_cancel₀ r (by norm_num),he,?_⟩
  intro d hd m n
  induction m generalizing n with
  | zero => simpa only [zero_add,pow_zero,mul_one] using hd n
  | succ m ih =>
    rw [show m+1+n = m+(n+1) by omega]
    have := he (n+1)
    apply (hc n _ _ (by positivity) (ih (n+1))).mono
    have e : C n * ε (n+1) = ε n / 2 := mul_div_cancel₀ _ (hC n).ne'
    rw [← mul_assoc,e,pow_succ]
    exact le_of_eq (by ring)

theorem sequence {s : X → ℂ} (hs : Hol A (E.U 0) s)
    {ε : ℕ → ℝ} (he : ∀ n, 0 < ε n) :
    ∃ t : ℕ → X → ℂ, t 0 = s ∧ (∀ n, Hol A (E.U n) (t n)) ∧
      ∀ n, (E.P n).Lift (fun x => t (n+1) x - t n x) (ε n) := by
  let D := fun n => { t : X → ℂ // Hol A (E.U n) t }
  have h (n) (a : D n) : ∃ b : D (n+1), (E.P n).Lift (fun x => b.val x - a.val x) (ε n) := by
    obtain ⟨t,ht,e⟩ := (E.P n).approx (E.reach n) a.val (a.property.mono (E.sub n)) (he n)
    exact ⟨⟨t,ht⟩,e⟩
  choose next hn using h
  let t : ∀ n, D n := Nat.rec ⟨s,hs⟩ next
  exact ⟨fun n => (t n).val,rfl,fun n => (t n).property,fun n => hn n (t n)⟩

theorem approximate {s : X → ℂ} (hs : Hol A (E.U 0) s) {r : ℝ} (hr : 0 < r) :
    ∃ t : A.Global, (E.P 0).Lift (fun x => A.val t x - s x) r := by
  obtain ⟨ε,h0,he,h⟩ := E.weights hr
  obtain ⟨t,rfl,ht,hd⟩ := E.sequence hs he
  have e (n) : (E.P n).Lift (fun x => Window.limit t x - t n x) (ε n * 2) :=
    Window.telescope (fun m => h _ hd m n)
  have hh : Hol A ⊤ (Window.limit t) := by
    apply hol_local
    intro x _
    obtain ⟨n,hx⟩ := E.cover x
    refine ⟨(E.P n).inner,le_top,hx,?_⟩
    exact ((e n).hol.add ((ht n).mono ((E.P n).inc.trans (E.sub n)))).congr
      (fun _ _ => sub_add_cancel _ _)
  obtain ⟨u,hu⟩ := hh.global
  exact ⟨u,by rw [hu,← h0]; exact e 0⟩

end Chain
end Oka.Grauert.Convexity
