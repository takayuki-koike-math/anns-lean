module

public import Oka.Division

@[expose] public section
/-! Degree bounds on generators of analytic relations between monic polynomials.
Translation of the last variable allows the same bound at nearby points. -/

noncomputable section
open Set Filter Metric Polynomial
open scoped Topology ContDiff
namespace Oka
set_option backward.isDefEq.respectTransparency false
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
open HolGerm
set_option maxHeartbeats 800000

def polynomialRelations {ι : Type} [Fintype ι]
    (P : ι → (HolGerm V)[X]) (N : ℕ) : Set (ι → (HolGerm (V × ℂ))) :=
  {g | ∃ r : ι → (HolGerm V)[X],
    (∀ i, (r i).natDegree ≤ N) ∧ (∑ i, P i * r i) = 0 ∧ g = fun i => polynomial (r i)}

theorem bounded_polynomial_relation_decomposition [FiniteDimensional ℂ V] {ι : Type} [Fintype ι] [DecidableEq ι]
    (P : ι → (HolGerm V)[X]) (N : ℕ) (k : ι)
    (hP : ∀ i, (P i).natDegree ≤ N) (hk : (P k).Monic) (hkN : (P k).natDegree = N)
    (g : ι → (HolGerm (V × ℂ))) (hg : ∑ i, polynomial (P i) * g i = 0) :
    ∃ (r : ι → (HolGerm V)[X]) (u : (HolGerm (V × ℂ))ˣ)
      (v : ι → (HolGerm (V × ℂ))),
      (∀ i, (r i).natDegree ≤ N) ∧ (∑ i, P i * r i) = 0 ∧
      ∀ j, (u : (HolGerm (V × ℂ))) * g j = polynomial (r j) +
        ∑ i, v i * ((if j = i then polynomial (P k) else 0) -
          (if j = k then polynomial (P i) else 0)) := by
  obtain ⟨Q, H, hQ, hQc, hH, huH, hPH, hdeg⟩ := monic_local_factor (P k) hk
  rw [hkN] at hdeg
  have hQu : polynomial Q ≠ 0 := fun h => hQ.ne_zero ((polynomial_eq_zero_iff Q).mp h)
  have hdiv (i : ι) := distinguished_division
    Q hQ hQc (g i)
  choose a ha v hv using hdiv
  have haN (i : ι) : (a i).natDegree ≤ Q.natDegree :=
    natDegree_le_of_degree_le (ha i).le
  let T := ∑ i, P i * a i
  have hTg : polynomial T = - polynomial Q * ∑ i, polynomial (P i) * v i := by
    have he : polynomial T + polynomial Q * ∑ i, polynomial (P i) * v i = 0 := by
      calc
        _ = ∑ i, polynomial (P i) * (polynomial (a i) + polynomial Q * v i) := by
          simp only [T, map_sum, map_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = 0 := by simpa only [← hv] using hg
    linear_combination he
  have hQT : Q ∣ T := by
    apply (distinguished_dvd_iff Q T hQ hQc).mp
    exact ⟨-∑ i, polynomial (P i) * v i, by rw [hTg]; ring⟩
  let S := T /ₘ Q
  have hTS : T = Q * S := by
    exact (modByMonic_add_div T Q).symm.trans (by
      rw [(modByMonic_eq_zero_iff_dvd hQ).mpr hQT, zero_add])
  have hSg : polynomial S = -∑ i, polynomial (P i) * v i := by
    apply mul_left_cancel₀ hQu
    rw [← map_mul, ← hTS, hTg]
    ring
  have hTN : T.natDegree ≤ N + Q.natDegree :=
    natDegree_sum_le_of_forall_le _ _ (fun i _ => natDegree_mul_le_of_le (hP i) (haN i))
  have hSN : S.natDegree ≤ N := by
    dsimp [S]
    rw [natDegree_divByMonic _ hQ]
    omega
  let r (j : ι) := H * a j - if j = k then S else 0
  have hr (j : ι) : (r j).natDegree ≤ N := by
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · exact natDegree_mul_le.trans (by have h := haN j; omega)
    · split_ifs <;> simp_all only [natDegree_zero, Nat.zero_le]
  have hrel : ∑ j, P j * r j = 0 := by
    have he : (∑ j, P j * r j) = H * T - P k * S := by
      simp only [r, mul_sub, Finset.sum_sub_distrib]
      congr 1
      · simp only [T, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      · simp
    rw [he, hPH, hTS]
    ring
  obtain ⟨u, hu⟩ := huH
  refine ⟨r, u, v, hr, hrel, ?_⟩
  intro j
  rw [hu]
  have hsum : (∑ i, v i * ((if j = i then polynomial (P k) else 0) -
        (if j = k then polynomial (P i) else 0))) =
      v j * polynomial (P k) - if j = k then ∑ i, v i * polynomial (P i) else 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    congr 1
    · simp
    · split_ifs <;> simp_all
  rw [hsum, show polynomial (r j) = polynomial H * polynomial (a j) -
    if j = k then polynomial S else 0 by dsimp [r]; split_ifs <;> simp]
  rw [hPH, map_mul, hSg, hv j]
  by_cases hj : j = k <;> simp only [hj, ite_true, ite_false]
  · have hcomm : (∑ i, polynomial (P i) * v i) = ∑ i, v i * polynomial (P i) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hcomm]
    ring
  · ring

theorem relation_mem_span_bounded_polynomial_relations [FiniteDimensional ℂ V] {ι : Type} [Fintype ι]
    [DecidableEq ι] (P : ι → (HolGerm V)[X]) (N : ℕ) (k : ι)
    (hP : ∀ i, (P i).natDegree ≤ N) (hk : (P k).Monic) (hkN : (P k).natDegree = N)
    (g : ι → (HolGerm (V × ℂ))) (hg : ∑ i, polynomial (P i) * g i = 0) :
    g ∈ Submodule.span (HolGerm (V × ℂ)) (polynomialRelations P N) := by
  let K := Submodule.span (HolGerm (V × ℂ)) (polynomialRelations P N)
  obtain ⟨r, u, v, hr, hrel, he⟩ :=
    bounded_polynomial_relation_decomposition P N k hP hk hkN g hg
  have hkos (i : ι) : (fun j => (if j = i then polynomial (P k) else 0) -
      (if j = k then polynomial (P i) else 0)) ∈ K := by
    apply Submodule.subset_span
    refine ⟨fun j => (if j = i then P k else 0) - (if j = k then P i else 0), ?_, ?_, ?_⟩
    · intro j
      apply (natDegree_sub_le _ _).trans
      apply max_le <;> split_ifs <;> simp_all only [natDegree_zero, Nat.zero_le, le_refl]
    · simp only [mul_sub, Finset.sum_sub_distrib]
      simp [mul_comm]
    · funext j
      split_ifs <;> simp_all
  have hrK : (fun j => polynomial (r j)) ∈ K := Submodule.subset_span ⟨r, hr, hrel, rfl⟩
  have huK : (u : (HolGerm (V × ℂ))) • g ∈ K := by
    have hh := K.add_mem hrK (K.sum_mem (t := Finset.univ) (fun i _ => K.smul_mem (v i) (hkos i)))
    convert hh using 1
    funext j
    simpa only [Pi.smul_apply, Pi.add_apply, Finset.sum_apply, smul_eq_mul] using he j
  have hh := K.smul_mem (↑(u⁻¹) : (HolGerm (V × ℂ))) huK
  simpa only [smul_smul, Units.inv_mul, one_smul] using hh

def polynomialAt (b : (HolGerm V)) : (HolGerm V)[X] →+* (HolGerm (V × ℂ)) :=
  polynomial.comp (algEquivAevalXAddC b).toRingHom

def polynomialRelationsAt {ι : Type} [Fintype ι]
    (P : ι → (HolGerm V)[X]) (N : ℕ) (b : (HolGerm V)) :
    Set (ι → (HolGerm (V × ℂ))) :=
  {g | ∃ r : ι → (HolGerm V)[X],
    (∀ i, (r i).natDegree ≤ N) ∧ (∑ i, P i * r i) = 0 ∧ g = fun i => polynomialAt b (r i)}

theorem natDegree_translate (b : (HolGerm V)) (p : (HolGerm V)[X]) :
    ((algEquivAevalXAddC b) p).natDegree = p.natDegree := by
  change (p.comp (X + C b)).natDegree = p.natDegree
  rw [natDegree_comp, natDegree_X_add_C, mul_one]

theorem relation_mem_span_bounded_polynomial_relations_at [FiniteDimensional ℂ V] {ι : Type} [Fintype ι]
    (P : ι → (HolGerm V)[X]) (N : ℕ) (k : ι) (b : (HolGerm V))
    (hP : ∀ i, (P i).natDegree ≤ N) (hk : (P k).Monic) (hkN : (P k).natDegree = N)
    (g : ι → (HolGerm (V × ℂ))) (hg : ∑ i, polynomialAt b (P i) * g i = 0) :
    g ∈ Submodule.span (HolGerm (V × ℂ)) (polynomialRelationsAt P N b) := by
  classical
  let e := algEquivAevalXAddC b
  have hnd (p : (HolGerm V)[X]) : (e p).natDegree = p.natDegree :=
    natDegree_translate b p
  have hnds (p : (HolGerm V)[X]) : (e.symm p).natDegree = p.natDegree := by
    rw [← hnd (e.symm p), e.apply_symm_apply]
  have hmonic : (e (P k)).Monic := hk.comp_X_add_C b
  have hh := relation_mem_span_bounded_polynomial_relations (fun i => e (P i)) N k
    (fun i => (hnd (P i)) ▸ hP i) hmonic ((hnd (P k)).trans hkN) g hg
  apply (Submodule.span_mono (show polynomialRelations (fun i => e (P i)) N ⊆
      polynomialRelationsAt P N b from ?_)) hh
  rintro v ⟨r, hr, hrel, hv⟩
  refine ⟨fun i => e.symm (r i), fun i => (hnds (r i)) ▸ hr i, ?_, ?_⟩
  · apply e.injective
    rw [map_sum, map_zero]
    simpa only [map_mul, e.apply_symm_apply] using hrel
  · rw [hv]
    funext i
    change polynomial (r i) = polynomial (e (e.symm (r i)))
    rw [e.apply_symm_apply]

end Oka
