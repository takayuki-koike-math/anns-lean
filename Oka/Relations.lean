module

public import Oka.Germ

@[expose] public section
/-! Uniform relations of holomorphic germs and induction on the number of equations. -/

noncomputable section
open Set Filter Polynomial
open scoped Topology ContDiff
namespace Oka
set_option backward.isDefEq.respectTransparency false
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- One common finite family on an open neighbourhood generates the relation
module of the given tuple in every stalk of that neighbourhood. -/
structure RelationGenerators {ι : Type} [Fintype ι] (f : ι → V → ℂ) (p : V) where
  domain : Set V
  isOpen : IsOpen domain
  point_mem : p ∈ domain
  analytic : ∀ i, AnalyticOnNhd ℂ (f i) domain
  count : ℕ
  generator : Fin count → ι → V → ℂ
  generator_analytic : ∀ l i, AnalyticOnNhd ℂ (generator l i) domain
  relation : ∀ l z, z ∈ domain → (∑ i, f i z * generator l i z) = 0
  generates : ∀ q (hq : q ∈ domain) (g : ι → (HolGerm V)),
    (∑ i, germAt (f i) q (analytic i q hq) * g i) = 0 →
    g ∈ Submodule.span (HolGerm V)
      (range (fun l i => germAt (generator l i) q (generator_analytic l i q hq)))

def Relations (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] : Prop :=
  ∀ {ι : Type} [Fintype ι] (f : ι → V → ℂ) (p : V),
    (∀ i, AnalyticAt ℂ (f i) p) → Nonempty (RelationGenerators f p)

theorem germAt_eq_iff {f g : V → ℂ} {p : V}
    (hf : AnalyticAt ℂ f p) (hg : AnalyticAt ℂ g p) :
    germAt f p hf = germAt g p hg ↔ f =ᶠ[𝓝 p] g := by
  refine ⟨?_, fun h => germAt_congr hf hg h⟩
  intro h
  have he : (fun z => f (z + p)) =ᶠ[𝓝 (0 : V)] (fun z => g (z + p)) :=
    Germ.coe_eq.mp (congrArg Subtype.val h)
  have ht : Tendsto (fun z : V => z - p) (𝓝 p) (𝓝 0) := by
    simpa only [ContinuousAt, sub_self] using
      (show ContinuousAt (fun z : V => z - p) p from continuousAt_id.sub continuousAt_const)
  change ∀ᶠ z in 𝓝 p, f z = g z
  filter_upwards [ht.eventually he] with z hz
  simpa only [sub_add_cancel] using hz

theorem exists_germAt_representative (a : (HolGerm V)) (p : V) :
    ∃ (f : V → ℂ) (hf : AnalyticAt ℂ f p), germAt f p hf = a := by
  let f := fun z : V => a.representative (z - p)
  have hf : AnalyticAt ℂ f p := a.representative_analytic.comp_of_eq
    (analyticAt_id.sub analyticAt_const) (sub_self p)
  refine ⟨f, hf, ?_⟩
  apply Subtype.ext
  change ((fun z => a.representative (z + p - p)) : Germ (𝓝 (0 : V)) ℂ) = a.val
  simpa only [add_sub_cancel_right] using a.representative_germ

theorem RelationGenerators.local_combination {ι : Type} [Fintype ι]
    {f : ι → V → ℂ} {p : V} (D : RelationGenerators f p)
    (q : V) (hq : q ∈ D.domain) (g : ι → V → ℂ)
    (hg : ∀ i, AnalyticAt ℂ (g i) q)
    (hrel : ∀ᶠ z in 𝓝 q, ∑ i, f i z * g i z = 0) :
    ∃ (c : Fin D.count → V → ℂ),
      (∀ l, AnalyticAt ℂ (c l) q) ∧
      ∀ᶠ z in 𝓝 q, ∀ i, g i z = ∑ l, c l z * D.generator l i z := by
  have ha : AnalyticAt ℂ (fun z => ∑ i, f i z * g i z) q := by
    convert Finset.analyticAt_sum Finset.univ (fun i _ => (D.analytic i q hq).mul (hg i)) using 1
    funext z; simp only [Finset.sum_apply, Pi.mul_apply]
  have he : (∑ i, germAt (f i) q (D.analytic i q hq) * germAt (g i) q (hg i)) = 0 := by
    have hh := germAt_congr ha analyticAt_const hrel
    rw [germAt_sum (fun i z => f i z * g i z) q
      (fun i => (D.analytic i q hq).mul (hg i)) ha] at hh
    exact hh
  obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun (HolGerm V)).mp
    (D.generates q hq (fun i => germAt (g i) q (hg i)) he)
  choose c hc hce using fun l => exists_germAt_representative (d l) q
  refine ⟨c, hc, Filter.eventually_all.mpr (fun i => ?_)⟩
  have hs : AnalyticAt ℂ (fun z => ∑ l, c l z * D.generator l i z) q := by
    convert Finset.analyticAt_sum Finset.univ
      (fun l _ => (hc l).mul (D.generator_analytic l i q hq)) using 1
    funext z; simp only [Finset.sum_apply, Pi.mul_apply]
  apply (germAt_eq_iff (hg i) hs).mp
  rw [germAt_sum (fun l z => c l z * D.generator l i z) q
    (fun l => (hc l).mul (D.generator_analytic l i q hq)) hs]
  change germAt (g i) q (hg i) =
    ∑ l, germAt (c l) q (hc l) * germAt (D.generator l i) q (D.generator_analytic l i q hq)
  simp only [hce]
  have hi := congrFun hd i
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hi.symm

theorem contract_sum {R ι κ : Type*} [CommSemiring R] [Fintype ι] [Fintype κ]
    (a : ι → R) (b : κ → ι → R) (c : κ → R) :
    (∑ i, a i * (∑ j, b j i * c j)) = ∑ j, (∑ i, a i * b j i) * c j := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The columns of a holomorphic matrix generate the kernel in every stalk
on a single neighbourhood of p. -/
structure MatrixGenerators {ρ ι : Type} [Fintype ρ] [Fintype ι]
    (A : ρ → ι → V → ℂ) (p : V) where
  domain : Set V
  isOpen : IsOpen domain
  point_mem : p ∈ domain
  analytic : ∀ r i, AnalyticOnNhd ℂ (A r i) domain
  count : ℕ
  generator : ι → Fin count → V → ℂ
  generator_analytic : ∀ i l, AnalyticOnNhd ℂ (generator i l) domain
  relation : ∀ r l x, x ∈ domain → (∑ i, A r i x * generator i l x) = 0
  generates : ∀ q (hq : q ∈ domain) (g : ι → (HolGerm V)),
    (∀ r, (∑ i, germAt (A r i) q (analytic r i q hq) * g i) = 0) →
    ∃ c : Fin count → (HolGerm V),
      ∀ i, g i = ∑ l, germAt (generator i l) q (generator_analytic i l q hq) * c l

/-- Induction on the number of rows does not use the dimension of the domain. -/
theorem matrix_fin_of_relations (h : Relations V) (m n : ℕ)
    (A : Fin m → Fin n → V → ℂ) (p : V) (hA : ∀ r i, AnalyticAt ℂ (A r i) p) :
    Nonempty (MatrixGenerators A p) := by
  classical
  induction m generalizing n with
  | zero =>
    let G (i l : Fin n) (_ : V) : ℂ := if i = l then 1 else 0
    have hG (i l : Fin n) : AnalyticOnNhd ℂ (G i l) univ := fun _ _ => analyticAt_const
    refine ⟨{ domain := univ, isOpen := isOpen_univ, point_mem := mem_univ _,
              analytic := fun r => Fin.elim0 r, count := n, generator := G,
              generator_analytic := hG, relation := fun r => Fin.elim0 r, generates := ?_ }⟩
    intro q hq g _
    refine ⟨g, ?_⟩
    intro i
    have he (l : Fin n) : germAt (G i l) q (hG i l q hq) =
        if i = l then 1 else 0 := by dsimp [G]; split_ifs <;> rfl
    simp only [he]
    simp
  | succ m ih =>
    obtain ⟨D⟩ := h (A 0) p (hA 0)
    let B (r : Fin m) (j : Fin D.count) (z : V) := ∑ i, A r.succ i z * D.generator j i z
    have hB (r : Fin m) (j : Fin D.count) : AnalyticAt ℂ (B r j) p := by
      convert Finset.analyticAt_sum Finset.univ
        (fun i _ => (hA r.succ i).mul (D.generator_analytic j i p D.point_mem)) using 1
      funext z
      simp only [B, Finset.sum_apply, Pi.mul_apply]
    obtain ⟨E⟩ := ih D.count B hB
    have hAe : ∀ᶠ z in 𝓝 p, ∀ r i, AnalyticAt ℂ (A r i) z :=
      Filter.eventually_all.mpr (fun r => Filter.eventually_all.mpr
        (fun i => (hA r i).eventually_analyticAt))
    obtain ⟨T, hTsub, hT, h0T⟩ := mem_nhds_iff.mp hAe
    let U := T ∩ (D.domain ∩ E.domain)
    have hU : IsOpen U := hT.inter (D.isOpen.inter E.isOpen)
    have h0U : p ∈ U := ⟨h0T, D.point_mem, E.point_mem⟩
    have hAU (r : Fin (m + 1)) (i : Fin n) : AnalyticOnNhd ℂ (A r i) U :=
      fun z hz => hTsub hz.1 r i
    let G (i : Fin n) (l : Fin E.count) (z : V) :=
      ∑ j, D.generator j i z * E.generator j l z
    have hG (i : Fin n) (l : Fin E.count) : AnalyticOnNhd ℂ (G i l) U := by
      intro z hz
      convert Finset.analyticAt_sum Finset.univ
        (fun j _ => (D.generator_analytic j i z hz.2.1).mul (E.generator_analytic j l z hz.2.2)) using 1
      funext w
      simp only [G, Finset.sum_apply, Pi.mul_apply]
    refine ⟨{ domain := U, isOpen := hU, point_mem := h0U, analytic := hAU,
              count := E.count, generator := G, generator_analytic := hG,
              relation := ?_, generates := ?_ }⟩
    · intro r l z hz
      change (∑ i, A r i z * ∑ j, D.generator j i z * E.generator j l z) = 0
      rw [contract_sum]
      refine Fin.cases ?_ (fun s => ?_) r
      · simp only [D.relation _ z hz.2.1, zero_mul, Finset.sum_const_zero]
      · exact E.relation s l z hz.2.2
    · intro q hq g hg
      let Aq (r : Fin (m + 1)) (i : Fin n) := germAt (A r i) q (hAU r i q hq)
      let Dq (j : Fin D.count) (i : Fin n) :=
        germAt (D.generator j i) q (D.generator_analytic j i q hq.2.1)
      let Eq (j : Fin D.count) (l : Fin E.count) :=
        germAt (E.generator j l) q (E.generator_analytic j l q hq.2.2)
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (HolGerm V)).mp
        (D.generates q hq.2.1 g (hg 0))
      have hc' (i : Fin n) : g i = ∑ j, Dq j i * c j := by
        have he := (congrFun hc i).symm
        simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using he
      have hBq (r : Fin m) (j : Fin D.count) :
          germAt (B r j) q (E.analytic r j q hq.2.2) = ∑ i, Aq r.succ i * Dq j i := by
        rw [germAt_sum (fun i z => A r.succ i z * D.generator j i z) q
          (fun i => (hAU r.succ i q hq).mul (D.generator_analytic j i q hq.2.1)) (E.analytic r j q hq.2.2)]
        rfl
      have hcb (r : Fin m) :
          (∑ j, germAt (B r j) q (E.analytic r j q hq.2.2) * c j) = 0 := by
        simp only [hBq]
        rw [← contract_sum]
        simpa only [← hc'] using hg r.succ
      obtain ⟨b, hb⟩ := E.generates q hq.2.2 c hcb
      refine ⟨b, ?_⟩
      intro i
      have hGq (l : Fin E.count) : germAt (G i l) q (hG i l q hq) =
          ∑ j, Dq j i * Eq j l := by
        rw [germAt_sum (fun j z => D.generator j i z * E.generator j l z) q
          (fun j => (D.generator_analytic j i q hq.2.1).mul (E.generator_analytic j l q hq.2.2)) (hG i l q hq)]
        rfl
      rw [hc']
      simp only [hGq, hb]
      exact contract_sum (fun j => Dq j i) (fun l j => Eq j l) b

theorem matrix_of_relations (h : Relations V) {ρ ι : Type} [Fintype ρ] [Fintype ι]
    (A : ρ → ι → V → ℂ) (p : V) (hA : ∀ r i, AnalyticAt ℂ (A r i) p) :
    Nonempty (MatrixGenerators A p) := by
  classical
  let er := Fintype.equivFin ρ
  let ei := Fintype.equivFin ι
  let B (r : Fin (Fintype.card ρ)) (i : Fin (Fintype.card ι)) := A (er.symm r) (ei.symm i)
  obtain ⟨D⟩ := matrix_fin_of_relations h _ _ B p (fun r i => hA _ _)
  have ha (r : ρ) (i : ι) : AnalyticOnNhd ℂ (A r i) D.domain := by
    simpa only [B, er.symm_apply_apply, ei.symm_apply_apply] using D.analytic (er r) (ei i)
  refine ⟨{ domain := D.domain, isOpen := D.isOpen, point_mem := D.point_mem,
            analytic := ha, count := D.count, generator := fun i l => D.generator (ei i) l,
            generator_analytic := fun i l => D.generator_analytic (ei i) l,
            relation := ?_, generates := ?_ }⟩
  · intro r l x hx
    have he := D.relation (er r) l x hx
    rw [← ei.sum_comp] at he
    simpa only [B, er.symm_apply_apply, ei.symm_apply_apply] using he
  · intro q hq g hg
    have hB (r : Fin (Fintype.card ρ)) :
        (∑ i, germAt (B r i) q (D.analytic r i q hq) * g (ei.symm i)) = 0 := by
      rw [← ei.sum_comp]
      simpa only [B, ei.symm_apply_apply] using hg (er.symm r)
    obtain ⟨c, hc⟩ := D.generates q hq (fun i => g (ei.symm i)) hB
    refine ⟨c, fun i => ?_⟩
    simpa only [ei.symm_apply_apply] using hc (ei i)

theorem matrix_zero_of_relations (h : Relations V) {ρ ι : Type} [Fintype ρ] [Fintype ι]
    (A : ρ → ι → V → ℂ) (hA : ∀ r i, AnalyticAt ℂ (A r i) 0) :
    Nonempty (MatrixGenerators A 0) := matrix_of_relations h A 0 hA

end Oka
