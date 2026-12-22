module

public import ANNS.ChapterIII.SingularRungeUnion
public import ANNS.ChapterIII.BumpGlobalApproximation

/-! # ANNS III.2.157. Exhaustion by Runge levels on reduced spaces -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1770000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Bumping.Runge.Singular

open Oka Oka.Transfer Oka.Stein Oka.Grauert
open Set Filter ComplexTangent
open scoped Topology
variable {X : Type} [TopologicalSpace X] {A : Functions X}
variable {U V W : Opens X} {f : C(U,ℂ)}
variable {x : X} {K L : Set X} {r : ℝ}
open ANNS.ChapterIII.Bumping.Support
open Oka.Grauert.Convexity
variable {D : Set X} {u v w : X → ℂ}
open Metric
variable {F : ℕ → X → ℂ} {k : ℕ}
variable {P : ℕ → Opens X} {B : ℕ → Set X}
open ComplexGeometry.AnalyticGeometry.Contraction (sublevel)
open ComplexGeometry.AnalyticGeometry.Exhaustion (Exhausts closed_levels)
open Plurisubharmonic.Space
variable {v₀ : X → ℝ} {c b : ℝ}

variable [LocallyCompactSpace X] [SecondCountableTopology X] [T2Space X] (a₀ : Atlas A)
include a₀

theorem uniform_limit (p : ∀ n, Hol A U (F n))
    (e : TendstoUniformlyOn F u atTop (U : Set X)) : Hol A U u := by
  have c (n : ℕ) : ContinuousOn (F n) (U : Set X) :=
    continuousOn_iff_continuous_domRestrict.mpr (continuous_hol (p n))
  let t (n : ℕ) : C(U,ℂ) := ⟨fun x => F n x.val,continuous_hol (p n)⟩
  let f : C(U,ℂ) := ⟨fun x => u x.val,continuousOn_iff_continuous_domRestrict.mp
    (e.continuousOn (Frequently.of_forall c))⟩
  have q : Tendsto t atTop (𝓝 f) := by
    apply ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr
    intro _ _
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε h
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp e ε h] with n a
    exact fun x _ => a _ x.property
  exact (Singular.closed a₀ U).mem_of_tendsto q (Eventually.of_forall fun n => p n)

theorem continue_on (m : ∀ n, Approximates A (P n) (P (n+1)))
    (c : ∀ n, IsCompact (B n)) (i : ∀ n, B n ⊆ P n) (j : ∀ n, (P n : Set X) ⊆ B (n+1))
    (o : ∀ x : X, ∃ n, x ∈ P n) (h : Hol A (P 0) u) (z : 0 < r) :
    ∃ w : X → ℂ, Hol A ⊤ w ∧ ∀ x ∈ B 0, ‖w x - u x‖ ≤ r := by
  obtain ⟨F,f,p,t⟩ := next m c i h (half_pos z)
  have a : Monotone P := monotone_nat_of_le_succ fun n => (m n).le
  have b : Monotone B := monotone_nat_of_le_succ fun n => (i n).trans (j n)
  refine ⟨pointLimit F,hol_local ?_,fun x hx => ?_⟩
  · intro x _
    obtain ⟨k,hx⟩ := o x
    have q := uniform_tail (F := F) (K := (P k : Set X)) (k := k+1) (half_pos z).le
      (fun n hn y hy => t n y (b hn (j k hy)))
    refine ⟨P k,le_top,hx,Singular.uniform_limit a₀ (fun n => (p (n+(k+1))).mono (a ?_)) q⟩
    omega
  have q := geometric_bound (F := F) (k := 0) x (half_pos z).le
    (fun n hn => t n x (b hn hx)) 0
  rw [zero_add,f,pow_zero,mul_one,dist_comm,dist_eq_norm] at q
  exact q.trans_eq (by ring)

/-- Extension to all of X. The initial finite set need not lie in the
    first larger level. Its values are included in every subsequent estimate. -/
theorem all_levels (d : Continuous v₀) (e : Exhausts v₀)
    (m : ∀ b ≥ c, ∀ t ≥ b, Approximates A (sublevel d b) (sublevel d t)) :
    Approximates A (sublevel d c) ⊤ := by
  refine ⟨le_top,?_⟩
  intro u h K k i D j _ o g r hr
  obtain ⟨b,s⟩ := ((k.union j.isCompact).image d).bddAbove
  let v (n : ℕ) : ℝ := max c b + n
  let B (n : ℕ) := {x | v₀ x ≤ v n}
  let P (n : ℕ) := sublevel d (v n + 1)
  have t (n : ℕ) : c ≤ v n + 1 := by unfold v; linarith [le_max_left c b,Nat.cast_nonneg (α := ℝ) n]
  have a : K ∪ D ⊆ B 0 := by
    intro x hx
    exact (s (mem_image_of_mem v₀ hx)).trans (by simp [v])
  have q (n : ℕ) : B n ⊆ P n := fun _ hx => lt_of_le_of_lt (show v₀ _ ≤ v n from hx) (lt_add_one (v n))
  have mn (n : ℕ) : v n + 1 = v (n+1) := by simp [v,add_assoc]
  have y (n : ℕ) : (P n : Set X) ⊆ B (n+1) :=
    fun _ hx => (show v₀ _ < v n + 1 from hx).le.trans_eq (mn n)
  obtain ⟨u₁,h₁,k₁,d₁⟩ := (m c le_rfl _ (t 0)).near h k i j
    (fun _ hx => q 0 (a (Or.inr hx))) o g (half_pos hr)
  have b₁ (n : ℕ) : Approximates A (P n) (P (n+1)) :=
    m _ (t n) _ ((mn n).trans_le (lt_add_one _).le)
  have b₂ (x : X) : ∃ n, x ∈ P n := by
    obtain ⟨n,w⟩ := exists_nat_gt (v₀ x - max c b)
    exact ⟨n,show v₀ x < max c b + n + 1 by linarith⟩
  obtain ⟨w,l₁,l₂⟩ := Singular.continue_on a₀ b₁ (fun n => closed_levels e d (v n)) q y b₂ h₁
    (half_pos hr)
  exact ⟨w,l₁,fun x hx => norm_step (l₂ _ (a (Or.inl hx))) (k₁ _ hx),
    fun x hx => norm_step (l₂ _ (a (Or.inr hx))) (d₁ _ hx)⟩

end ANNS.ChapterIII.Bumping.Runge.Singular
