module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.MeanValue

/-! # Combining the nonzero germs of a finite family of real analytic tests -/

@[expose] public section

open Set Filter Metric Topology

namespace ANNS.ChapterIII.Triangulations.WeierstrassLift

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- If the product vanishes near zero, the second factor vanishes near
any point where the first does not. Analytic continuation on a common
ball propagates this back to zero. -/
theorem real_germ_mul {a b : V → ℝ} (ha : AnalyticAt ℝ a 0) (hb : AnalyticAt ℝ b 0)
    (hna : ¬ ∀ᶠ x in 𝓝 (0 : V), a x = 0) (hnb : ¬ ∀ᶠ x in 𝓝 (0 : V), b x = 0) :
    ¬ ∀ᶠ x in 𝓝 (0 : V), a x * b x = 0 := by
  intro hz
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp
    ((ha.eventually_analyticAt.and hb.eventually_analyticAt).and hz)
  have ex : ∃ y ∈ ball (0 : V) r, a y ≠ 0 := by
    by_contra hn
    apply hna
    filter_upwards [ball_mem_nhds (0 : V) hr] with y hy
    exact Classical.byContradiction fun he => hn ⟨y,hy,he⟩
  obtain ⟨y,hy,hny⟩ := ex
  have ha' : AnalyticAt ℝ a y := (h hy).1.1
  have he : b =ᶠ[𝓝 y] (fun _ => 0) := by
    filter_upwards [isOpen_ball.mem_nhds hy,ha'.continuousAt.eventually_ne hny] with z hz' hnz
    exact (mul_eq_zero.mp (h hz').2).resolve_left hnz
  have hb' : AnalyticOnNhd ℝ b (ball (0 : V) r) := fun _ ht => (h ht).1.2
  have eq := hb'.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (convex_ball _ _).isPreconnected hy he
  apply hnb
  filter_upwards [ball_mem_nhds (0 : V) hr] with z hz'
  exact eq hz'

variable {I : Type} [Finite I] {g : I → V → ℝ}

/-- The active tests admit a single nonzero product germ. If all tests
vanish identically near zero, the product is the constant one. -/
theorem real_union (hg : ∀ i, AnalyticAt ℝ (g i) 0) :
    ∃ f : V → ℝ, AnalyticAt ℝ f 0 ∧ (¬ ∀ᶠ x in 𝓝 (0 : V), f x = 0) ∧
      ∀ᶠ x in 𝓝 (0 : V), f x = 0 ↔ ∃ i, (¬ ∀ᶠ z in 𝓝 (0 : V), g i z = 0) ∧
        g i x = 0 := by
  classical
  let _ := Fintype.ofFinite I
  let A := Finset.univ.filter fun i => ¬ ∀ᶠ z in 𝓝 (0 : V), g i z = 0
  have good (s : Finset I) (hs : s ⊆ A) :
      AnalyticAt ℝ (fun x => ∏ i ∈ s, g i x) 0 ∧
      (¬ ∀ᶠ x in 𝓝 (0 : V), (∏ i ∈ s, g i x) = 0) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty]
      exact ⟨analyticAt_const,fun h => one_ne_zero h.self_of_nhds⟩
    | @insert i s hi ih =>
      have hsub : s ⊆ A := fun j hj => hs (Finset.mem_insert_of_mem hj)
      have ha := (Finset.mem_filter.mp (hs (Finset.mem_insert_self i s))).2
      obtain ⟨hb,hn⟩ := ih hsub
      simp only [Finset.prod_insert hi]
      exact ⟨(hg i).mul hb,real_germ_mul (hg i) hb ha hn⟩
  obtain ⟨hf,hn⟩ := good A (Finset.Subset.refl _)
  refine ⟨fun x => ∏ i ∈ A, g i x,hf,hn,Eventually.of_forall fun x => ?_⟩
  simp only [A,Finset.prod_eq_zero_iff,Finset.mem_filter,Finset.mem_univ,true_and]

end ANNS.ChapterIII.Triangulations.WeierstrassLift
