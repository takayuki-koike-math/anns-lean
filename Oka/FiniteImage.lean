module

public import Oka.FiniteModel

/-! Analyticity of a finite image by testing the constant polynomial and using closedness. -/

@[expose] public section
noncomputable section
open Set Filter Polynomial
open scoped Topology ContDiff Classical
namespace Oka.FiniteMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
open Second Metric HolGerm
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

variable {Z : Set (V × ℂ)}

def Model.solutions (M : Model Z) (x : V) (y : ℂ) : Prop :=
  polynomialFamily M.c (x,y) = 0 ∧ ∀ j, polynomialFamily (M.a j) (x,y) = 0

theorem Model.tests (M : Model Z) (n : ℕ) :
    Tests (0 : V) (fun x v => ∀ y, M.solutions x y → (word n v).eval y = 0) := by
  have hp : AP (family M.c) := AP.ofFn M.c M.analytic
  have hQ (j) : AP (family (M.a j)) := AP.ofFn _ (M.coeff j)
  apply (eliminate_tests n M.d (AnalyticSetAt.full 0)
    (show AnalyticAt ℂ (fun _ : V => (1 : ℂ)) 0 from analyticAt_const)
    hp _ hQ (fun x _ _ => ⟨(family_monic M.top x).1.ne_zero, (family_monic M.top x).2.le⟩)).congr
  intro x v
  simp only [mem_univ, forall_const, ne_eq, one_ne_zero, not_false_eq_true,
    solutions, and_imp, family, word, polynomialFamily]

theorem Model.closed_near (M : Model Z) : ∀ᶠ q in 𝓝 (0 : V),
    (¬ ∃ y, M.solutions q y) → ∀ᶠ x in 𝓝 q, ¬ ∃ y, M.solutions x y := by
  filter_upwards [Filter.eventually_all.mpr (fun i => (M.analytic i).eventually_analyticAt),
    Filter.eventually_all.mpr (fun j => Filter.eventually_all.mpr
      (fun i => (M.coeff j i).eventually_analyticAt))] with q hc ha hq
  have he := all_roots_near hc M.top (B := fun z => ¬ ∀ j, polynomialFamily (M.a j) z = 0)
    (by
      intro y hy
      obtain ⟨j,hj⟩ := not_forall.mp (fun h => hq ⟨y, hy, h⟩)
      filter_upwards [(polynomialFamily_analytic (M.a j) (q,y) (ha j)).continuousAt.eventually_ne hj]
        with z hz h using hz (h j))
  filter_upwards [he] with x hx
  rintro ⟨y,hy⟩
  exact hx y hy.1 hy.2

variable [FiniteDimensional ℂ V]

/-- Testing constants gives generators of the vanishing ideal on the image.
Off this closed image the germ 1 belongs to that ideal, so the generators cut it out. -/
theorem Model.image_analytic (M : Model Z) : AnalyticSetAt (Prod.fst '' Z) 0 := by
  have h : Generated (0 : V) (fun x (v : Fin 1 → ℂ) => (∃ y, M.solutions x y) → v 0 = 0) := by
    apply ((M.tests 0).restricts (okaII V)).generated.congr
    intro x v
    simp [word_eval]
  obtain ⟨m,G,hG,hz,hgen⟩ := h
  refine ⟨m, fun j => G j 0, fun j => hG j 0, ?_⟩
  filter_upwards [M.eqn, M.closed_near, hz, hgen] with x he hc hx hg
  have him : x ∈ Prod.fst '' Z ↔ ∃ y, M.solutions x y := by
    constructor
    · rintro ⟨⟨x,y⟩, hxy, rfl⟩
      exact ⟨y,(he y).mp hxy⟩
    · rintro ⟨y,hy⟩
      exact ⟨(x,y),(he y).mpr hy,rfl⟩
  rw [him]
  constructor
  · intro h j
    simpa [combine] using hx (fun i => if j = i then 1 else 0) h
  · intro h
    by_contra h'
    obtain ⟨b,_,hb⟩ := hg (fun _ _ => 1) (fun _ => analyticAt_const)
      ((hc h').mono (fun _ hn hh => (hn hh).elim))
    simpa [combine, h] using hb.self_of_nhds 0

end Oka.FiniteMap
