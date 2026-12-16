module

public import Oka.BranchLocus
public import Oka.Graph

/-! Analyticity on the simple locus and bounds that remain uniform when roots coalesce. -/

@[expose] public section
noncomputable section
open Set Filter Polynomial
open scoped Topology ContDiff Classical
namespace Oka.Weak
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
open Second FiniteMap
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

variable {n : ℕ} {p : V} {c : Fin (n+1) → V → ℂ}

theorem family_coeff (hc : ∀ i, AnalyticAt ℂ (c i) p) (i : ℕ) :
    AnalyticAt ℂ (fun x => (family c x).coeff i) p := by
  have ha : AnalyticAt ℂ ((form c hc).coeff i).val p := ((form c hc).coeff i).property
  apply ha.congr
  refine Eventually.of_forall fun x => ?_
  dsimp only
  rw [← form_map hc x, coeff_map]
  rfl

omit [NormedAddCommGroup V] [NormedSpace ℂ V] in
theorem reduce_degree (ht : ∀ x, c (Fin.last n) x = 1) (hn : 0 < n)
    (r : Fin (n+1) → V → ℂ) (x : V) :
    (family r x - C ((family r x).coeff n) * family c x).natDegree < n := by
  have hd := (family_monic ht x).2
  have h1 : (family c x).coeff n = 1 := by
    unfold family word
    rw [ofFn_coeff_eq_val_of_lt _ (Nat.lt_succ_self n)]
    exact ht x
  have hr : (family r x).natDegree ≤ n := Nat.le_of_lt_succ (ofFn_natDegree_lt (by omega) _)
  suffices (family r x - C ((family r x).coeff n) * family c x).natDegree ≤ n-1 by omega
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [coeff_sub,coeff_C_mul]
  by_cases h : i = n
  · rw [h,h1,mul_one,sub_self]
  rw [coeff_eq_zero_of_natDegree_lt (show (family r x).natDegree < i by omega),
    coeff_eq_zero_of_natDegree_lt (show (family c x).natDegree < i by omega),mul_zero,sub_zero]

def hypersurface (c : Fin (n+1) → V → ℂ) := {z | polynomialFamily c z = 0}

def interpolant (c : Fin (n+1) → V → ℂ) (f : V × ℂ → ℂ) (x : V) :=
  numerator (family c x) (fun y => f (x,y))

/-- On the simple locus uniqueness identifies the symmetric formula with the
reduced remainder of an ordinary local holomorphic representative. -/
theorem interpolant_analytic [FiniteDimensional ℂ V] (hn : 0 < n)
    (ht : ∀ x, c (Fin.last n) x = 1) (hc : ∀ i, AnalyticAt ℂ (c i) p)
    (hb : branch c p ≠ 0) {f : V × ℂ → ℂ}
    (hf : ∀ y, polynomialFamily c (p,y) = 0 → Regular (hypersurface c) f (p,y)) (j : ℕ) :
    AnalyticAt ℂ (fun x => (interpolant c f x).coeff j) p := by
  obtain ⟨r,hr,he⟩ := interpolate hc ht (hypersurface c) (fun z => vertical c z * f z) (by
    intro y hy
    obtain ⟨g,hg,hge⟩ := hf y hy
    exact ⟨vertical c * g,(vertical_analytic hc y).mul hg,
      hge.mono (fun z hz h => congrArg (vertical c z * ·) (hz h))⟩)
  apply ((family_coeff hr j).sub ((family_coeff hr n).mul (family_coeff hc j))).congr
  filter_upwards [he, (branch_analytic hc).continuousAt.eventually_ne hb] with x hx hbx
  let Q := family r x - C ((family r x).coeff n) * family c x
  have hd := (family_monic ht x).2
  have eq : interpolant c f x = Q := by
    apply numerator_unique ((branch_ne ht x).mp hbx) (hd.symm ▸ hn)
      (show Q.natDegree < (family c x).natDegree by rw [hd]; exact reduce_degree ht hn r x)
    intro y hy
    unfold Q
    rw [eval_sub,eval_mul,hy,mul_zero,sub_zero]
    exact hx y hy hy
  rw [eq]
  simp only [Q,coeff_sub,coeff_C_mul,Pi.sub_apply,Pi.mul_apply]

theorem interpolant_bound (ht : ∀ x, c (Fin.last n) x = 1)
    (hc : ∀ i, AnalyticAt ℂ (c i) p) (M : ℝ) (hm : 0 ≤ M) (j : ℕ) :
    ∃ L : ℝ, ∀ᶠ x in 𝓝 p, ∀ f : V × ℂ → ℂ,
      (∀ y, polynomialFamily c (x,y) = 0 → ‖f (x,y)‖ ≤ M) →
      ‖(interpolant c f x).coeff j‖ ≤ L := by
  let K := ∑ i, (‖c i p‖ + 1)
  let R := max 1 (n * K)
  have hk : 0 ≤ K := Finset.sum_nonneg (fun i _ => by positivity)
  have hr : 0 ≤ R := le_trans zero_le_one (le_max_left _ _)
  refine ⟨n * (M * ∑ i ∈ Finset.Icc (j+1) n, R ^ (i-(j+1)) * K), ?_⟩
  have ha (i) : ∀ᶠ x in 𝓝 p, ‖c i x‖ ≤ K := by
    have hle : ‖c i p‖ + 1 ≤ K := Finset.single_le_sum (f := fun i => ‖c i p‖ + 1)
      (fun i _ => by positivity) (Finset.mem_univ i)
    exact ((hc i).continuousAt.norm.eventually_lt_const
      (show ‖c i p‖ < K by linarith)).mono (fun _ h => h.le)
  filter_upwards [Filter.eventually_all.mpr ha] with x hx f hf
  obtain ⟨hmon,hd⟩ := family_monic ht x
  have hR : (∑ i : Fin n, ‖c i.castSucc x‖) ≤ n * K := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hx (Fin.castSucc (n := n) i))
  have hC (i) (hi : i ≤ (family c x).natDegree) : ‖(family c x).coeff i‖ ≤ K := by
    unfold family word
    rw [ofFn_coeff_eq_val_of_lt _ (show i < n+1 by omega)]
    exact hx _
  have h := numerator_bound hmon.ne_zero (fun y => f (x,y)) hm hr hk
    (fun y hy => ⟨hf y hy,(root_bound ht x y hy).trans (max_le_max le_rfl hR)⟩) hC j
  rw [hd] at h
  exact h

end Oka.Weak
