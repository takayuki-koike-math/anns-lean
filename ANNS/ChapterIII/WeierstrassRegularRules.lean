module

public import ANNS.ChapterIII.WeierstrassRule
public import ANNS.ChapterIII.WeierstrassSampleCurve

/-! # Simultaneous vertical regularization of analytic sign rules on a compact set -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

open scoped Classical
open Set Topology Filter ANNS.SimplicialStars
namespace ANNS.ChapterIII.Triangulations.WeierstrassLift

open Metric

variable {k : ℕ} {x : Space k} {R : Space k → Space k → Prop}

def VerticalAt (f : Space k → ℝ) (x : Space k) : Prop :=
  AnalyticAt ℝ f x ∧ ((∀ᶠ z in 𝓝 x, f z = 0) ∨
    ¬ ∀ᶠ t in 𝓝 (0 : ℝ), f (x + (0,t)) = 0)

def VerticalRule (x : Space k) (R : Space k → Space k → Prop) : Prop :=
  ∃ (J : Type) (_ : Finite J) (g : J → Space k → ℝ) (D : Set (Space k)),
    (∀ j, VerticalAt (g j) x) ∧ D ∈ 𝓝 x ∧
      ∀ y ∈ D, ∀ z ∈ D, (∀ i, MatchSign (g i y) (g i z)) → R y z

theorem Rule.box (h : Rule x R) :
    ∃ (J : Type) (_ : Finite J) (g : J → Space k → ℝ) (r : ℝ), 0 < r ∧
      (∀ j, AnalyticOnNhd ℝ (g j) (ball x (4*r))) ∧
      (∀ j, (∀ᶠ q in 𝓝 x, g j q = 0) → ∀ q ∈ ball x (4*r), g j q = 0) ∧
      ∀ y ∈ ball x r, ∀ z ∈ ball x r, (∀ i, MatchSign (g i y) (g i z)) → R y z := by
  obtain ⟨J,t,g,D,hg,hd,ht⟩ := h
  have he : ∀ᶠ q in 𝓝 x, ∀ i, (∀ᶠ z in 𝓝 x, g i z = 0) → g i q = 0 := by
    apply eventually_all.mpr
    intro i
    by_cases hi : ∀ᶠ z in 𝓝 x, g i z = 0
    · exact hi.mono fun _ e _ => e
    exact Eventually.of_forall fun _ h => (hi h).elim
  have ha : ∀ᶠ q in 𝓝 x, ∀ i, AnalyticAt ℝ (g i) q :=
    eventually_all.mpr fun i => (hg i).eventually_analyticAt
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (inter_mem hd (he.and ha))
  have hm : ball x (4*(r/4)) ⊆ ball x r := ball_subset_ball (by linarith)
  have hm' : ball x (r/4) ⊆ ball x r := ball_subset_ball (by linarith)
  exact ⟨J,t,g,r/4,by linarith,fun i _ hu => (hs (hm hu)).2.2 i,
    fun i h _ hu => (hs (hm hu)).2.1 i h,
    fun y hy z hz => ht _ (hs (hm' hy)).1 _ (hs (hm' hz)).1⟩

theorem regularize {K : Set (Space k)} (hk : IsCompact K) (h : ∀ x ∈ K, Rule x R) :
    ∃ e : Space k ≃ₜ Space k, ∀ x, e x ∈ K → VerticalRule x (fun y z => R (e y) (e z)) := by
  choose J t g r hr hg hz he using fun x : K => (h _ x.property).box
  obtain ⟨A,hA⟩ := hk.elim_finite_subcover (fun x : K => ball x.val (r x))
    (fun _ => isOpen_ball) (fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩,mem_ball_self (hr _)⟩)
  let _ := t
  let I := Σ x : ↥A, {j : J x.val // ¬ ∀ᶠ q in 𝓝 x.val.val, g x.val j q = 0}
  let p := fun i : I => i.1.val.val
  let ρ := fun i : I => r i.1.val
  let F := fun i : I => g i.1.val i.2.val
  obtain ⟨e,ha,hv⟩ := common_shear (r := ρ) (p := p) (F := F)
    (fun _ => hr _) (fun _ => hg _ _) (fun i => i.2.property)
  refine ⟨e,?_⟩
  intro x hx
  obtain ⟨u,hu,hm⟩ := mem_iUnion₂.mp (hA hx)
  let U := ball u.val (r u)
  have hU : e ⁻¹' U ∈ 𝓝 x := e.continuous.continuousAt.preimage_mem_nhds
    (isOpen_ball.mem_nhds hm)
  have hs : U ⊆ ball u.val (4*r u) := ball_subset_ball (by linarith [hr u])
  refine ⟨J u,t u,fun j => g u j ∘ e,e ⁻¹' U,?_,hU,fun _ hy _ hy' => he u _ hy _ hy'⟩
  intro j
  refine ⟨(hg u j _ (hs hm)).comp (ha x),?_⟩
  by_cases h0 : ∀ᶠ q in 𝓝 u.val, g u j q = 0
  · exact Or.inl (Eventually.mono hU fun _ hq => hz u j h0 _ (hs hq))
  exact Or.inr (hv ⟨⟨u,hu⟩,⟨j,h0⟩⟩ x hm)

end ANNS.ChapterIII.Triangulations.WeierstrassLift
