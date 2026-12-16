module

public import Oka.Relations
public import Oka.PolynomialRelations

@[expose] public section
/-! Encode bounded-degree polynomial relations by a finite matrix on the base.
A common set of generators for this matrix lifts to all nearby points upstairs. -/

noncomputable section
open Set Filter Polynomial
open scoped Topology ContDiff
namespace Oka
set_option backward.isDefEq.respectTransparency false
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
set_option maxHeartbeats 800000
open scoped Classical

def coefficientMatrix {R ι : Type*} [CommRing R] (N : ℕ) (P : ι → R[X])
    (l : Fin (2 * N + 1)) (ik : ι × Fin (N + 1)) : R :=
  (P ik.1 * X ^ ik.2.val).coeff l.val

theorem coefficient_relation_eq {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq R]
    (N : ℕ) (P : ι → R[X]) (a : ι × Fin (N + 1) → R) (l : Fin (2 * N + 1)) :
    (∑ i, P i * ofFn (N + 1) (fun k => a (i, k))).coeff l.val =
      ∑ ik, coefficientMatrix N P l ik * a ik := by
  simp only [ofFn_eq_sum_monomial, Finset.mul_sum, AddMonoidAlgebra.coeff_sum,
    Finsupp.coe_finsetSum, Finset.sum_apply, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  have he : P i * monomial k.val (a (i, k)) = (P i * X ^ k.val) * C (a (i, k)) := by
    rw [← C_mul_X_pow_eq_monomial]
    ring
  rw [he, coeff_mul_C]
  rfl

theorem bounded_relation_iff_coefficient_kernel {R ι : Type*} [CommRing R]
    [Fintype ι] [DecidableEq R] (N : ℕ) (P : ι → R[X])
    (hP : ∀ i, (P i).natDegree ≤ N) (a : ι × Fin (N + 1) → R) :
    (∑ i, P i * ofFn (N + 1) (fun k => a (i, k))) = 0 ↔
      ∀ l : Fin (2 * N + 1), (∑ ik, coefficientMatrix N P l ik * a ik) = 0 := by
  constructor
  · intro he l
    rw [← coefficient_relation_eq, he, coeff_zero]
  · intro he
    ext l : 2
    rw [coeff_zero]
    by_cases hl : l < 2 * N + 1
    · rw [coefficient_relation_eq N P a ⟨l, hl⟩]
      exact he ⟨l, hl⟩
    · apply coeff_eq_zero_of_natDegree_lt
      have hdeg : (∑ i, P i * ofFn (N + 1) (fun k => a (i, k))).natDegree ≤ N + N := by
        apply natDegree_sum_le_of_forall_le
        intro i _
        apply natDegree_mul_le_of_le (hP i)
        exact Nat.le_of_lt_succ (ofFn_natDegree_lt (by omega) _)
      omega

theorem coefficientMatrix_analytic {ι : Type} (N : ℕ)
    (c : ι → Fin (N + 1) → V → ℂ) (p : V)
    (hc : ∀ i k, AnalyticAt ℂ (c i k) p) (l : Fin (2 * N + 1)) (ik : ι × Fin (N + 1)) :
    AnalyticAt ℂ (fun x => coefficientMatrix N (fun i => ofFn (N + 1) (fun k => c i k x)) l ik) p := by
  simp only [coefficientMatrix, coeff_mul_X_pow']
  split_ifs with hkl
  · by_cases hlt : l.val - ik.2.val < N + 1
    · simpa only [ofFn_coeff_eq_val_of_lt _ hlt] using hc ik.1 ⟨_, hlt⟩
    · simp only [ofFn_coeff_eq_zero_of_ge _ (Nat.le_of_not_gt hlt)]
      exact analyticAt_const
  · exact analyticAt_const

theorem coefficientMatrix_germ {ι : Type} (N : ℕ)
    (c : ι → Fin (N + 1) → V → ℂ) (a : V)
    (hc : ∀ i k, AnalyticAt ℂ (c i k) a) (l : Fin (2 * N + 1)) (ik : ι × Fin (N + 1))
    (hM : AnalyticAt ℂ
      (fun x => coefficientMatrix N (fun i => ofFn (N + 1) (fun k => c i k x)) l ik) a) :
    germAt
      (fun x => coefficientMatrix N (fun i => ofFn (N + 1) (fun k => c i k x)) l ik) a hM =
      coefficientMatrix N (fun i => ofFn (N + 1)
        (fun k => germAt (c i k) a (hc i k))) l ik := by
  classical
  simp only [coefficientMatrix, coeff_mul_X_pow']
  split_ifs with hkl
  · by_cases hlt : l.val - ik.2.val < N + 1
    · simp only [ofFn_coeff_eq_val_of_lt _ hlt]
    · simp only [ofFn_coeff_eq_zero_of_ge _ (Nat.le_of_not_gt hlt)]
      rfl
  · rfl

structure UniformPolynomialRelationGenerators {ι : Type} [Fintype ι] (N : ℕ)
    (c : ι → Fin (N + 1) → V → ℂ) where
  domain : Set V
  isOpen : IsOpen domain
  point_mem : (0 : V) ∈ domain
  analytic : ∀ i k, AnalyticOnNhd ℂ (c i k) domain
  count : ℕ
  coefficient : Fin count → ι × Fin (N + 1) → V → ℂ
  coefficient_analytic : ∀ l ik, AnalyticOnNhd ℂ (coefficient l ik) domain
  relation : ∀ l x, x ∈ domain →
    (∑ i, ofFn (N + 1) (fun k => c i k x) *
      ofFn (N + 1) (fun k => coefficient l (i, k) x)) = 0
  generates : ∀ a (ha : a ∈ domain) (r : ι → (HolGerm V)[X]),
    (∀ i, (r i).natDegree ≤ N) →
    (∑ i, ofFn (N + 1) (fun k => germAt (c i k) a (analytic i k a ha)) * r i) = 0 →
    ∃ d : Fin count → (HolGerm V), ∀ i,
      r i = ∑ l, C (d l) * ofFn (N + 1)
        (fun k => germAt (coefficient l (i, k)) a (coefficient_analytic l (i, k) a ha))

theorem exists_uniformPolynomialRelationGenerators (hV : Relations V) {ι : Type} [Fintype ι] (N : ℕ)
    (c : ι → Fin (N + 1) → V → ℂ) (hc : ∀ i k, AnalyticAt ℂ (c i k) 0) :
    Nonempty (UniformPolynomialRelationGenerators N c) := by
  classical
  let M (l : Fin (2 * N + 1)) (ik : ι × Fin (N + 1)) (x : V) :=
    coefficientMatrix N (fun i => ofFn (N + 1) (fun k => c i k x)) l ik
  obtain ⟨D⟩ := matrix_zero_of_relations hV M (coefficientMatrix_analytic N c 0 hc)
  have hce : ∀ᶠ x in 𝓝 (0 : V), ∀ i k, AnalyticAt ℂ (c i k) x :=
    Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr
      (fun k => (hc i k).eventually_analyticAt))
  obtain ⟨T, hTsub, hT, h0T⟩ := mem_nhds_iff.mp hce
  let U := T ∩ D.domain
  have hU : IsOpen U := hT.inter D.isOpen
  have h0U : (0 : V) ∈ U := ⟨h0T, D.point_mem⟩
  have hcU (i : ι) (k : Fin (N + 1)) : AnalyticOnNhd ℂ (c i k) U :=
    fun x hx => hTsub hx.1 i k
  have hGU (l : Fin D.count) (ik : ι × Fin (N + 1)) :
      AnalyticOnNhd ℂ (D.generator ik l) U := fun x hx => D.generator_analytic ik l x hx.2
  refine ⟨{ domain := U, isOpen := hU, point_mem := h0U, analytic := hcU,
            count := D.count, coefficient := fun l ik => D.generator ik l,
            coefficient_analytic := hGU, relation := ?_, generates := ?_ }⟩
  · intro l x hx
    apply (bounded_relation_iff_coefficient_kernel N
      (fun i => ofFn (N + 1) (fun k => c i k x))
      (fun i => Nat.le_of_lt_succ (ofFn_natDegree_lt (by omega) _))
      (fun ik => D.generator ik l x)).mpr
    intro s
    exact D.relation s l x hx.2
  · intro a ha r hr hrel
    let P (i : ι) := ofFn (N + 1) (fun k => germAt (c i k) a (hcU i k a ha))
    let v (ik : ι × Fin (N + 1)) := (r ik.1).coeff ik.2.val
    have hrec (i : ι) : ofFn (N + 1) (fun k => v (i, k)) = r i :=
      ofFn_comp_toFn_eq_id_of_natDegree_lt (n := N + 1) (p := r i) (by have h := hr i; omega)
    have hv : ∀ s, (∑ ik, coefficientMatrix N P s ik * v ik) = 0 := by
      apply (bounded_relation_iff_coefficient_kernel N P
        (fun i => Nat.le_of_lt_succ (ofFn_natDegree_lt (by omega) _)) v).mp
      simpa only [hrec] using hrel
    have hvM (s : Fin (2 * N + 1)) :
        (∑ ik, germAt (M s ik) a (D.analytic s ik a ha.2) * v ik) = 0 := by
      simpa only [M, coefficientMatrix_germ N c a (fun i k => hcU i k a ha)] using hv s
    obtain ⟨d, hd⟩ := D.generates a ha.2 v hvM
    refine ⟨d, ?_⟩
    intro i
    ext k : 2
    simp only [AddMonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply, coeff_C_mul]
    by_cases hk : k < N + 1
    · simp only [ofFn_coeff_eq_val_of_lt _ hk]
      simpa only [mul_comm] using hd (i, ⟨k, hk⟩)
    · rw [coeff_eq_zero_of_natDegree_lt (by have h := hr i; omega)]
      simp only [ofFn_coeff_eq_zero_of_ge _ (Nat.le_of_not_gt hk), mul_zero, Finset.sum_const_zero]

def constantCoefficient (b : ℂ) : (HolGerm V) :=
  HolGerm.ofFun (fun _ => b) analyticAt_const

def polynomialFamily {n : ℕ} (c : Fin n → V → ℂ) (z : V × ℂ) : ℂ :=
  (ofFn n (fun k => c k z.1)).eval z.2

omit [NormedAddCommGroup V] [NormedSpace ℂ V] in
theorem polynomialFamily_eq_sum {n : ℕ} (c : Fin n → V → ℂ) (z : V × ℂ) :
    polynomialFamily c z = ∑ k, c k z.1 * z.2 ^ k.val := by
  simp only [polynomialFamily, ofFn_eq_sum_monomial, eval_finsetSum, eval_monomial]

theorem polynomialFamily_analytic {n : ℕ} (c : Fin n → V → ℂ) (p : V × ℂ)
    (hc : ∀ k, AnalyticAt ℂ (c k) p.1) : AnalyticAt ℂ (polynomialFamily c) p := by
  have ht (k : Fin n) : AnalyticAt ℂ (fun z : V × ℂ => c k z.1 * z.2 ^ k.val) p :=
    ((hc k).comp_of_eq analyticAt_fst rfl).mul (analyticAt_snd.pow k.val)
  convert Finset.analyticAt_sum Finset.univ (fun k _ => ht k) using 1
  funext z
  simp only [Finset.sum_apply, polynomialFamily_eq_sum]

theorem polynomialAt_C (b : (HolGerm V)) (a : (HolGerm V)) :
    polynomialAt b (C a) = HolGerm.polynomial (C a) := by
  change HolGerm.polynomial ((C a).comp (X + C b)) = _
  rw [C_comp]

theorem polynomialAt_X (b : (HolGerm V)) :
    polynomialAt b X = HolGerm.polynomial X + HolGerm.polynomial (C b) := by
  change HolGerm.polynomial (X.comp (X + C b)) = _
  rw [X_comp, map_add]

theorem polynomialAt_C_function (b : (HolGerm V)) (f : V → ℂ) (a : V)
    (hf : AnalyticAt ℂ f a) :
    (polynomialAt b (C (germAt f a hf))).val =
      ((fun z : V × ℂ => f (z.1 + a)) : Germ (𝓝 (0 : V × ℂ)) ℂ) := by
  rw [polynomialAt_C]
  change HolGerm.evalLast (C (germAt f a hf)) = _
  simp only [HolGerm.evalLast, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
  rfl

theorem polynomialAt_X_function (b : ℂ) :
    (polynomialAt (constantCoefficient (V := V) b) X).val =
      ((fun z : V × ℂ => z.2 + b) : Germ (𝓝 (0 : V × ℂ)) ℂ) := by
  rw [polynomialAt_X]
  change HolGerm.evalLast X +
    HolGerm.evalLast (C (constantCoefficient (V := V) b)) = _
  simp only [HolGerm.evalLast, Polynomial.coe_eval₂RingHom,
    Polynomial.eval₂_C, Polynomial.eval₂_X]
  rfl

theorem germAt_polynomialFamily {n : ℕ} (c : Fin n → V → ℂ) (p : V × ℂ)
    (hc : ∀ k, AnalyticAt ℂ (c k) p.1) :
    germAt (polynomialFamily c) p (polynomialFamily_analytic c p hc) =
      polynomialAt (constantCoefficient (V := V) p.2)
        (ofFn n (fun k => germAt (c k) p.1 (hc k))) := by
  rw [ofFn_eq_sum_monomial, map_sum]
  apply Subtype.ext
  rw [show (∑ k : Fin n, polynomialAt (constantCoefficient (V := V) p.2)
      (monomial k.val (germAt (c k) p.1 (hc k)))).val =
    ∑ k : Fin n, (polynomialAt (constantCoefficient (V := V) p.2)
      (monomial k.val (germAt (c k) p.1 (hc k)))).val from
      map_sum (holSubring (V × ℂ)).subtype _ _]
  have ht (k : Fin n) : (polynomialAt (constantCoefficient (V := V) p.2)
      (monomial k.val (germAt (c k) p.1 (hc k)))).val =
      ((fun z : V × ℂ => c k (z.1 + p.1) * (z.2 + p.2) ^ k.val) :
        Germ (𝓝 (0 : V × ℂ)) ℂ) := by
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow]
    change (polynomialAt (constantCoefficient (V := V) p.2) (C (germAt (c k) p.1 (hc k)))).val *
      (polynomialAt (constantCoefficient (V := V) p.2) X).val ^ k.val = _
    rw [polynomialAt_C_function, polynomialAt_X_function]
    rfl
  simp only [ht]
  change Germ.coeRingHom (𝓝 (0 : V × ℂ)) (fun z => polynomialFamily c (z + p)) =
    ∑ k, Germ.coeRingHom (𝓝 (0 : V × ℂ))
      (fun z => c k (z.1 + p.1) * (z.2 + p.2) ^ k.val)
  rw [← map_sum]
  congr 1
  funext z
  simp only [Finset.sum_apply, polynomialFamily_eq_sum, Prod.fst_add, Prod.snd_add]

theorem exists_preparedRelationGenerators [FiniteDimensional ℂ V] (hV : Relations V) {ι : Type} [Fintype ι]
    (N : ℕ) (c : ι → Fin (N + 1) → V → ℂ) (hc : ∀ i k, AnalyticAt ℂ (c i k) 0)
    (k : ι) (hmonic : ∀ᶠ x in 𝓝 (0 : V), c k (Fin.last N) x = 1) :
    Nonempty (RelationGenerators (fun i => polynomialFamily (c i)) 0) := by
  obtain ⟨D⟩ := exists_uniformPolynomialRelationGenerators hV N c hc
  obtain ⟨T, hTsub, hT, h0T⟩ := mem_nhds_iff.mp hmonic
  let U := (D.domain ∩ T) ×ˢ (univ : Set ℂ)
  have hU : IsOpen U := (D.isOpen.inter hT).prod isOpen_univ
  have h0U : (0 : V × ℂ) ∈ U := ⟨⟨D.point_mem, h0T⟩, mem_univ _⟩
  have hfU (i : ι) : AnalyticOnNhd ℂ (polynomialFamily (c i)) U :=
    fun z hz => polynomialFamily_analytic _ _ (fun j => D.analytic i j z.1 hz.1.1)
  let G (l : Fin D.count) (i : ι) := polynomialFamily (fun j => D.coefficient l (i, j))
  have hGU (l : Fin D.count) (i : ι) : AnalyticOnNhd ℂ (G l i) U :=
    fun z hz => polynomialFamily_analytic _ _ (fun j => D.coefficient_analytic l (i, j) z.1 hz.1.1)
  refine ⟨{ domain := U, isOpen := hU, point_mem := h0U, analytic := hfU,
            count := D.count, generator := G, generator_analytic := hGU,
            relation := ?_, generates := ?_ }⟩
  · intro l z hz
    have he := congrArg (Polynomial.eval z.2) (D.relation l z.1 hz.1.1)
    simpa only [G, polynomialFamily, eval_finsetSum, eval_mul, eval_zero] using he
  · intro q hq g hg
    let P (i : ι) := ofFn (N + 1)
      (fun j => germAt (c i j) q.1 (D.analytic i j q.1 hq.1.1))
    have hPN (i : ι) : (P i).natDegree ≤ N :=
      Nat.le_of_lt_succ (ofFn_natDegree_lt (by omega) _)
    have htop : (P k).coeff N = 1 := by
      rw [ofFn_coeff_eq_val_of_lt _ (Nat.lt_succ_self N)]
      apply Subtype.ext
      apply Germ.coe_eq.mpr
      have htend : Tendsto (fun z : V => z + q.1) (𝓝 0) (𝓝 q.1) := by
        simpa only [id_eq, zero_add] using (continuousAt_id.add_const q.1).tendsto (x := (0 : V))
      filter_upwards [htend.eventually (hT.mem_nhds hq.1.2)] with z hz
      exact hTsub hz
    have hPk : (P k).Monic := monic_of_natDegree_le_of_coeff_eq_one N (hPN k) htop
    have hPkN : (P k).natDegree = N :=
      natDegree_eq_of_le_of_coeff_ne_zero (hPN k) (by rw [htop]; exact one_ne_zero)
    have hgP : (∑ i, polynomialAt (constantCoefficient (V := V) q.2) (P i) * g i) = 0 := by
      have he (i : ι) : germAt (polynomialFamily (c i)) q (hfU i q hq) =
          polynomialAt (constantCoefficient (V := V) q.2) (P i) :=
        germAt_polynomialFamily (c i) q (fun j => D.analytic i j q.1 hq.1.1)
      simpa only [he] using hg
    have hspan := relation_mem_span_bounded_polynomial_relations_at P N k
      (constantCoefficient (V := V) q.2) hPN hPk hPkN g hgP
    let K := Submodule.span (HolGerm (V × ℂ))
      (range (fun l i => germAt (G l i) q (hGU l i q hq)))
    apply (Submodule.span_le.mpr (show polynomialRelationsAt P N (constantCoefficient (V := V) q.2) ⊆ K from ?_)) hspan
    rintro v ⟨r, hr, hrel, hv⟩
    obtain ⟨d, hd⟩ := D.generates q.1 hq.1.1 r hr hrel
    have he : v = ∑ l, polynomialAt (constantCoefficient (V := V) q.2) (C (d l)) •
        (fun i => germAt (G l i) q (hGU l i q hq)) := by
      rw [hv]
      funext i
      rw [hd i, map_sum]
      simp only [map_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro l _
      rw [show germAt (G l i) q (hGU l i q hq) = _ from
        germAt_polynomialFamily (fun j => D.coefficient l (i, j)) q
          (fun j => D.coefficient_analytic l (i, j) q.1 hq.1.1)]
    rw [he]
    exact K.sum_mem (fun l _ => K.smul_mem _ (Submodule.subset_span (mem_range_self l)))

end Oka
