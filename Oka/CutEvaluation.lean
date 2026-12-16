module

public import Oka.CutRates

/-! Evaluation of a subexponential series on the graph, in the topology of uniform convergence on compacta. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Cut
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein AnalyticSheaf Transfer Montel Summation
variable {X : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] {A : Functions X} {U L : Opens X}
variable (sm : Smooth A)
variable {s : Coeff A.R U} {k : L ≤ U} {x : Grid → Coeff A.R U}



theorem hol_cont_ev (p : U) :
    let _ := (hol sm U).metric
    Continuous (A.ev p) := by
  let _ := (hol sm U).metric
  let K : Compacts U := ⟨{p},isCompact_singleton⟩
  exact (show Continuous (fun g : C(K,ℂ) => g ⟨p,rfl⟩) from by fun_prop).comp
    ((continuous_apply K).comp (hol_emb sm U).continuous)

theorem hol_sum (t : ℕ → Coeff A.R U)
    (ht : ∀ K, Summable (fun n => samples A U (t n) K)) :
    let _ := (hol sm U).metric
    ∃ y, HasSum t y := by
  let _ := (hol sm U).metric
  let b : Values U := fun K => ∑' n, samples A U (t n) K
  have hb : HasSum (samples A U ∘ t) b := by
    apply tendsto_pi_nhds.mpr
    intro K
    simp only [Finset.sum_apply,Function.comp_apply]
    exact (ht K).hasSum
  obtain ⟨a,ha⟩ := (hol_emb sm U).isClosed_range.mem_of_tendsto hb.tendsto_sum_nat
    (Eventually.of_forall (fun n => ⟨∑ i ∈ Finset.range n, t i,by simp⟩))
  exact ⟨a,((hol_emb sm U).isInducing.hasSum_iff t a).mp (ha.symm ▸ hb)⟩

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] in
theorem OpenCut.bound (h : OpenCut A s k) : UnitBound A (ρ A.R k s) := by
  intro p
  rw [A.res]
  exact (h _).mp p.property

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] in
theorem ev_term (s : Coeff A.R U) (k : L ≤ U) (n : ℕ) (a : Coeff A.R U) (p : L) :
    A.ev p ((coeffAxis s k).term n a) =
      A.ev (Opens.inclusion k p) s ^ n * A.ev (Opens.inclusion k p) a := by
  change A.ev p ((ρ A.R k s)^n * ρ A.R k a) = _
  rw [map_mul,map_pow,A.res,A.res]

theorem hol_series (h : OpenCut A s k) (hx : Rates A x) (i d : ℕ) :
    let _ := (hol sm L).metric
    ∃ a, HasSum (fun n => (coeffAxis s k).term n (x (i,d+n))) a := by
  let _ := (hol sm L).metric
  apply hol_sum
  intro K
  obtain ⟨r,hr,hl,hb⟩ := h.bound.compact K
  obtain ⟨u,hu,hv⟩ := exists_between hl
  have up := hr.trans_lt hu
  have hc : Continuous (Opens.inclusion k) := continuous_subtypeVal.subtype_mk _
  obtain ⟨C,hC,_,he⟩ := hx (K.map _ hc) u up hv
  apply Summable.of_norm_bounded
    ((hasSum_geometric_of_lt_one (div_nonneg hr up.le) ((div_lt_one up).mpr hu)).mul_right
      (C i / u^d)).summable
  intro n
  apply (ContinuousMap.norm_le _ (mul_nonneg (pow_nonneg (div_nonneg hr up.le) _)
    (div_nonneg (hC i) (pow_nonneg up.le _)))).mpr
  intro p
  change ‖A.ev p.val _‖ ≤ _
  rw [ev_term,norm_mul,norm_pow]
  have e : ‖A.ev (Opens.inclusion k p.val) s‖ ≤ r := by
    simpa only [A.res] using hb p
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) e n)
    (norm_nonneg _)).trans
  rw [div_pow]
  have hh : u^(d+n) * ‖A.ev (Opens.inclusion k p.val) (x (i,d+n))‖ ≤ C i :=
    he i (d+n) ⟨_,mem_image_of_mem _ p.property⟩
  rw [pow_add] at hh
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hh (pow_nonneg hr n)]

theorem hol_series_ev {a : Coeff A.R L} {i d : ℕ}
    (ha : let _ := (hol sm L).metric
          HasSum (fun n => (coeffAxis s k).term n (x (i,d+n))) a) (p : L) :
    HasSum (fun n => A.ev (Opens.inclusion k p) s ^ n *
      A.ev (Opens.inclusion k p) (x (i,d+n))) (A.ev p a) := by
  let _ := (hol sm L).metric
  simpa only [Function.comp_def,ev_term] using ha.map (A.ev p) (hol_cont_ev sm p)

theorem hol_eval (h : OpenCut A s k) (hx : Rates A x) {y : ℕ → Coeff A.R L} :
    Eval (hol sm L) (coeffAxis s k) x y ↔ ∀ i (p : L),
      HasSum (fun n => A.ev (Opens.inclusion k p) s ^ n *
        A.ev (Opens.inclusion k p) (x (i,n))) (A.ev p (y i)) := by
  let _ := (hol sm L).metric
  constructor
  · intro e i p
    simpa only [Function.comp_def,ev_term] using (e i).map (A.ev p) (hol_cont_ev sm p)
  · intro e i
    obtain ⟨a,ha⟩ := hol_series sm h hx i 0
    have eq : a = y i := by
      apply A.ext
      intro p
      have hh := hol_series_ev sm ha p
      simp only [zero_add] at hh
      exact hh.unique (e i p)
    simpa only [eq,zero_add] using ha

end Oka.Grauert.Cut
