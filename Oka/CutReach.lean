module

public import Oka.CutRows
public import Oka.CutGraph
public import Oka.CompactAtoms

/-! A compact restriction gives ℓ¹ expansions with vanishing row norms. The property propagates to smaller opens by evaluating parameter series. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology Classical
namespace Oka.Grauert.Cut
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Summation
variable {R : Type} [Ring R] {S : Gauge R}
variable {H : Type} [AddCommGroup H] [TopologicalSpace H] [IsTopologicalAddGroup H] [T2Space H]
variable [Module R H] [ContinuousConstSMul R H] {D : Probes H} {t : ℕ → H}
variable {E F : Type} [AddCommGroup E] [AddCommGroup F]
variable {P : Space E} {Q : Space F}


def Reach (P : Space E) (v : Bounded D (Gauge.mult t) S) (f : E → H) : Prop :=
  ∀ x : ℕ → E, P.zero x → ∃ m : ℕ → S.Space, Small atTop m ∧ ∀ i, v.sum (m i) = f (x i)

variable {v : Bounded D (Gauge.mult t) S}
variable {f : E → H} {g : F →+ H} {A : Axis E F}

theorem Reach.step (h : Reach P v f)
    (lift : ∀ y : ℕ → F, Q.zero y → ∃ x, P.rapid x ∧ Eval Q A x y)
    (c : let _ := Q.metric; Continuous g)
    (weight : ∀ d : Grid → ℝ, (∀ p, 0 < d p) → Tendsto d cofinite (𝓝 1) →
      ∃ a : Grid → R, Geometric S a ∧
        let _ := P.real
        ∀ p x, a p • f ((d p ^ p.2) • x) = g (A.term p.2 x)) :
    Reach Q v g := by
  let _ := P.real
  let _ := P.metric
  let _ := Q.metric
  intro y hy
  obtain ⟨x,hx,he⟩ := lift y hy
  obtain ⟨d,hd,hl,ht⟩ := Growth.normalize (show Growth x from hx)
  obtain ⟨a,ha,hw⟩ := weight d hd hl
  obtain ⟨m,hm,em⟩ := h _ (ht.comp unpair_top)
  let w (p : Grid) := m (Nat.pairEquiv p)
  have es (p : Grid) : v.sum (w p) = f ((d p ^ p.2) • x p) := by
    simpa only [w,Function.comp_apply,Equiv.symm_apply_apply] using em (Nat.pairEquiv p)
  have hs : Small cofinite w := fun i => (hm i).comp pair_top
  refine ⟨_,small_combine hs ha,?_⟩
  intro i
  apply HasSum.unique (eval_combine v hs ha i)
  simp only [es,hw]
  exact (he i).map g c

section
variable [MetricSpace E] [Module ℝ E] [ContinuousSMul ℝ E]

theorem normalize_zero {x : ℕ → E} (hx : Tendsto x atTop (𝓝 0))
    {L : Set E} (h : L ∈ 𝓝 (0:E)) :
    ∃ b : ℕ → ℝ, (∀ i, 0 < b i) ∧ Tendsto b atTop (𝓝 0) ∧
      ∀ i, (b i)⁻¹ • x i ∈ L := by
  obtain ⟨k,hk,he⟩ := diagonal tendsto_id (fun n i => ((n:ℝ)+1) • x i)
    (fun n => by simpa using hx.const_smul ((n:ℝ)+1))
  obtain ⟨O,ho,op,z⟩ := mem_nhds_iff.mp h
  obtain ⟨V,W,hv,_,h₀,hw,hs⟩ := generalized_tube_lemma (isCompact_singleton (x := (0:ℝ)))
    he.isCompact_insert_range (op.preimage
      (show Continuous (fun p : ℝ × E => p.1 • p.2) from continuous_fst.smul continuous_snd))
    (by rintro ⟨_,_⟩ ⟨rfl,_⟩; simpa using z)
  obtain ⟨r,hr,hr'⟩ := ((eventually_mem_nhdsWithin (s := Ioi (0:ℝ))).and
    (eventually_mem_set.mpr (mem_nhdsWithin_of_mem_nhds (hv.mem_nhds (h₀ (mem_singleton _)))))).exists
  change 0 < r at hr
  refine ⟨fun i => (r * ((k i:ℝ)+1))⁻¹,fun i => by positivity,?_,?_⟩
  · have ht : Tendsto (fun n : ℕ => 1 / ((n:ℝ)+1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [Function.comp_def,mul_comm] using (ht.comp hk).mul_const r⁻¹
  intro i
  rw [inv_inv,← smul_smul]
  exact ho (hs (show (r,((k i:ℝ)+1) • x i) ∈ V ×ˢ W from
    ⟨hr',hw (Or.inr (mem_range_self i))⟩))

end

theorem sparse (S : Gauge R) (σ : ℝ →+* R)
    (hn : ∀ i r, 0 ≤ r → ‖S.j (σ r) i‖ ≤ r)
    (b : ℝ) (hb : 0 ≤ b) {e : ℕ → ℕ} (he : Function.Injective e) :
    ∃ m : S.Space, (∀ i, ‖m.val i‖ ≤ 2 * b) ∧
      (∀ n, S.coeff (e n) m = σ (b * (1/2:ℝ)^n)) ∧
      ∀ j ∉ range e, S.coeff j m = 0 := by
  let a (n : ℕ) := σ (b * (1/2:ℝ)^n)
  let c := Function.extend e a (fun _ => 0)
  have hs (i : S.ι) : ∃ l, HasSum (fun n => ‖S.j (c n) i‖) l ∧ l ≤ 2 * b := by
    have bd (n : ℕ) : ‖S.j (c (e n)) i‖ ≤ (1/2:ℝ)^n * b := by
      rw [show c (e n) = a n from he.extend_apply _ _ _,mul_comm _ b]
      exact hn _ _ (by positivity)
    have sm := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) bd
      (hasSum_geometric_two.mul_right b).summable
    refine ⟨_,?_,hasSum_le bd sm.hasSum (hasSum_geometric_two.mul_right b)⟩
    refine (he.hasSum_iff (f := fun n => ‖S.j (c n) i‖) ?_).mp sm.hasSum
    intro j hj
    unfold c
    rw [Function.extend_apply' _ _ _ hj,map_zero,Pi.zero_apply,norm_zero]
  choose l hl hm using hs
  have hc : S.Normal c := fun i => (hl i).summable
  refine ⟨S.make c hc,fun i => ?_,fun n => ?_,fun j hj => ?_⟩
  · have t := S.total (S.make c hc) i
    simp only [Gauge.coeff_make] at t
    exact (t.unique (hl i)).trans_le (hm i)
  · rw [Gauge.coeff_make]
    exact he.extend_apply _ _ _
  · rw [Gauge.coeff_make]
    exact Function.extend_apply' _ _ _ hj

omit [ContinuousConstSMul R H] in
theorem sparse_sum (v : Bounded D (Gauge.mult t) S) (σ : ℝ →+* R)
    (b : ℝ) {e : ℕ → ℕ} (he : Function.Injective e)
    {m : S.Space} (a : ∀ n, S.coeff (e n) m = σ (b * (1/2:ℝ)^n))
    (z : ∀ j ∉ range e, S.coeff j m = 0) :
    Tendsto (fun N => ∑ j ∈ Finset.range N, σ (b * (1/2:ℝ)^j) • t (e j))
      atTop (𝓝 (v.sum m)) := by
  have hs : HasSum (fun n => S.coeff n m • t n) (v.sum m) := v.computes m
  have h := (he.hasSum_iff (f := fun n => S.coeff n m • t n)
    (fun i hi => by rw [z i hi,zero_smul])).mpr hs
  simpa only [Function.comp_def,a] using h.tendsto_sum_nat


/-- Joint compactness in base and fibre, with a neighbourhood measured in
the source topology. No finite-rank decomposition of the map is required. -/
def CompactMap (P : Space E) (Q : Space F) (r : E → F) :=
  let _ := P.metric
  let _ := Q.metric
  ∃ K, IsCompact K ∧ r ⁻¹' K ∈ 𝓝 (0:E)

def Atoms (P : Space E) (Q : Space F) (r : E → F) (z : ℕ → F) :=
  let _ := P.metric
  let _ := Q.metric
  let _ := Q.real
  ∀ᶠ x in 𝓝 (0:E), ∃ e : ℕ → ℕ, Function.Injective e ∧
    Tendsto (fun N => ∑ j ∈ Finset.range N, ((1/2:ℝ)^j) • z (e j)) atTop (𝓝 (r x))

theorem CompactMap.atoms {r : E → F} (h : CompactMap P Q r) :
    ∃ z : ℕ → F, Q.zero z ∧ Atoms P Q r z := by
  let _ := P.metric
  let _ := Q.metric
  let _ := Q.real
  let _ := Q.scalar
  let _ := Q.iso
  obtain ⟨K,hK,e⟩ := h
  obtain ⟨z,hz,he⟩ := Cut.atoms hK
  refine ⟨z,hz,?_⟩
  filter_upwards [e] with x hx
  exact he _ hx

theorem Atoms.reach {r : E → F} {z : ℕ → F}
    (h : Atoms P Q r z) (hr : P.linear Q r)
    (σ : ℝ →+* R) (hn : ∀ i s, 0 ≤ s → ‖S.j (σ s) i‖ ≤ s)
    (g : F →+ H) (hc : let _ := Q.metric; Continuous g)
    (hl : let _ := Q.real; ∀ (s : ℝ) x, g (s • x) = σ s • g x)
    (v : Bounded D (Gauge.mult (fun j => g (z j))) S) : Reach P v (fun x => g (r x)) := by
  let _ := P.metric
  let _ := P.real
  let _ := P.scalar
  let _ := Q.metric
  let _ := Q.real
  intro x hx
  obtain ⟨b,hb,ht,he⟩ := normalize_zero (show Tendsto x atTop (𝓝 0) from hx) h
  choose e hi hm using he
  choose m h₁ h₂ h₃ using fun n => sparse S σ hn (b n) (hb n).le (hi n)
  refine ⟨m,?_,?_⟩
  · intro i
    apply squeeze_zero (fun _ => norm_nonneg _) (fun n => h₁ n i)
    simpa using ht.const_mul 2
  intro n
  have h' := ((show Continuous g from hc).tendsto _).comp (hm n)
  have h'' := h'.const_smul (σ (b n))
  have heq : r ((b n)⁻¹ • x n) = (b n)⁻¹ • r (x n) := hr _ _
  have e' : σ (b n) • g (r ((b n)⁻¹ • x n)) = g (r (x n)) := by
    rw [heq,← hl,smul_inv_smul₀ (hb n).ne']
  apply tendsto_nhds_unique (sparse_sum v σ _ (hi n) (h₂ n) (h₃ n))
  rw [e'] at h''
  simpa only [Function.comp_apply,map_sum,Finset.smul_sum,hl,map_mul,mul_smul] using h''

end Oka.Grauert.Cut
