module

public import Oka.Direction

@[expose] public section
/-! Oka I in relation form. The induction step uses the matrix theorem in dimension n
to handle any finite tuple in dimension n + 1. -/

noncomputable section
open Set Filter Polynomial
open scoped Topology ContDiff
namespace Oka
set_option backward.isDefEq.respectTransparency false
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

open scoped Classical
set_option maxHeartbeats 800000

/-- Over a zero-dimensional space a holomorphic germ is determined by its value. -/
theorem HolGerm.value_injective [Subsingleton V] :
    Function.Injective (HolGerm.value (V := V)) := by
  intro a b hab
  apply Subtype.ext
  rw [← a.representative_germ, ← b.representative_germ]
  apply Germ.coe_eq.mpr
  apply Eventually.of_forall
  intro z
  rw [Subsingleton.elim z 0]
  exact (congrArg Germ.value a.representative_germ).trans
    (hab.trans (congrArg Germ.value b.representative_germ.symm))

/-- The base case is finite dimensional linear algebra over the residue field. -/
theorem Relations.of_subsingleton [Subsingleton V] : Relations V := by
  intro ι _ f p hf
  let L : (ι → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun v => ∑ i, f i p * v i
      map_add' := by intro a b; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by intro c a; simp [Finset.mul_sum, mul_left_comm] }
  obtain ⟨n, G, hG⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (IsNoetherian.noetherian (LinearMap.ker L))
  have ha (i : ι) (z : V) : AnalyticAt ℂ (f i) z := Subsingleton.elim p z ▸ hf i
  refine ⟨{ domain := univ, isOpen := isOpen_univ, point_mem := mem_univ p,
            analytic := fun i z _ => ha i z, count := n, generator := fun l i _ => G l i,
            generator_analytic := fun _ _ _ _ => analyticAt_const,
            relation := ?_, generates := ?_ }⟩
  · intro l z _
    rw [Subsingleton.elim z p]
    have hl : G l ∈ LinearMap.ker L := hG ▸ Submodule.subset_span (mem_range_self l)
    exact LinearMap.mem_ker.mp hl
  · intro q _ g hg
    have hmem : (fun i => HolGerm.value (g i)) ∈ Submodule.span ℂ (range G) := by
      rw [hG, LinearMap.mem_ker]
      change ∑ i, f i p * HolGerm.value (g i) = 0
      simpa only [map_sum, map_mul, map_zero, germAt_value, Subsingleton.elim q p] using
        congrArg HolGerm.value hg
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hmem
    apply (Submodule.mem_span_range_iff_exists_fun (HolGerm V)).mpr
    refine ⟨fun l => HolGerm.ofFun (fun _ : V => c l) analyticAt_const, ?_⟩
    funext i
    apply HolGerm.value_injective
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul,
      HolGerm.value_ofFun, germAt_value] using congrFun hc i

variable {ι : Type} [Fintype ι]

theorem exists_relationGenerators_of_zero (f : ι → V → ℂ)
    (hf : ∀ i, AnalyticAt ℂ (f i) 0) (hz : ∀ i, ∀ᶠ z in 𝓝 (0 : V), f i z = 0) :
    Nonempty (RelationGenerators f 0) := by
  have hfa : ∀ᶠ z in 𝓝 (0 : V), ∀ i, AnalyticAt ℂ (f i) z :=
    Filter.eventually_all.mpr (fun i => (hf i).eventually_analyticAt)
  obtain ⟨U, hUsub, hU, h0U⟩ := mem_nhds_iff.mp (hfa.and (Filter.eventually_all.mpr hz))
  let e := Fintype.equivFin ι
  let G (l : Fin (Fintype.card ι)) (i : ι) (_ : V) : ℂ := if e i = l then 1 else 0
  have hG (l : Fin (Fintype.card ι)) (i : ι) : AnalyticOnNhd ℂ (G l i) U :=
    fun _ _ => analyticAt_const
  refine ⟨{ domain := U, isOpen := hU, point_mem := h0U,
            analytic := fun i z hz => (hUsub hz).1 i,
            count := Fintype.card ι, generator := G, generator_analytic := hG,
            relation := ?_, generates := ?_ }⟩
  · intro l z hz
    simp only [(hUsub hz).2, zero_mul, Finset.sum_const_zero]
  · intro q hq g _
    let K := Submodule.span (HolGerm V)
      (range (fun l i => germAt (G l i) q (hG l i q hq)))
    have he : g = ∑ l, g (e.symm l) • (fun i => germAt (G l i) q (hG l i q hq)) := by
      funext i
      have hh (l : Fin (Fintype.card ι)) : germAt (G l i) q (hG l i q hq) =
          if e i = l then 1 else 0 := by dsimp [G, germAt]; split_ifs <;> rfl
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hh]
      simp
    rw [he]
    exact K.sum_mem (fun l _ => K.smul_mem _ (Submodule.subset_span (mem_range_self l)))

theorem exists_relationGenerators_zero_center [FiniteDimensional ℂ V]
    (hbase : Relations V) (f : ι → V × ℂ → ℂ)
    (hf : ∀ i, AnalyticAt ℂ (f i) 0) : Nonempty (RelationGenerators f 0) := by
  obtain ⟨L, hP⟩ := finite_preparation f hf
  let P (i : ι) : AnalyticUnitPolynomialFactor (fun z => f i (L z)) := Classical.choice (hP i)
  have hfL (i : ι) : AnalyticAt ℂ (fun z => f i (L z)) 0 :=
    (hf i).comp_of_eq (L.analyticAt 0) (map_zero L)
  let s := Finset.univ.filter (fun i => ∀ x, (P i).coefficient (Fin.last (P i).degree) x = 1)
  by_cases hs : s.Nonempty
  · obtain ⟨k, hks, hmax⟩ := s.exists_max_image (fun i => (P i).degree) hs
    let N := (P k).degree
    have hdeg (i : ι) : (P i).degree ≤ N := by
      rcases (P i).monic_or_zero with hi | hi
      · exact hmax i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
      · rw [hi.1]; exact Nat.zero_le _
    let c (i : ι) := paddedCoefficient (P i).coefficient N
    have hc (i : ι) (j : Fin (N + 1)) : AnalyticAt ℂ (c i j) 0 :=
      paddedCoefficient_analytic (P i).coefficient (P i).coefficient_analytic N j
    have htop : ∀ᶠ x in 𝓝 (0 : V), c k (Fin.last N) x = 1 := by
      apply Eventually.of_forall
      intro x
      simp only [c, N, paddedCoefficient, Fin.val_last, dite_eq_left (Nat.lt_succ_self _)]
      have he : (⟨(P k).degree, Nat.lt_succ_self (P k).degree⟩ : Fin ((P k).degree + 1)) =
          Fin.last (P k).degree := Fin.ext rfl
      rw [he]
      exact (Finset.mem_filter.mp hks).2 x
    obtain ⟨D⟩ := exists_preparedRelationGenerators hbase N c hc k htop
    have hfa : ∀ᶠ z in 𝓝 (0 : V × ℂ), ∀ i, AnalyticAt ℂ (fun w => f i (L w)) z :=
      Filter.eventually_all.mpr (fun i => (hfL i).eventually_analyticAt)
    have hua : ∀ᶠ z in 𝓝 (0 : V × ℂ), ∀ i, AnalyticAt ℂ (P i).unit z :=
      Filter.eventually_all.mpr (fun i => (P i).unit_analytic.eventually_analyticAt)
    have hun : ∀ᶠ z in 𝓝 (0 : V × ℂ), ∀ i, (P i).unit z ≠ 0 :=
      Filter.eventually_all.mpr (fun i => (P i).unit_analytic.continuousAt.eventually_ne (P i).unit_nonzero)
    have hfactor : ∀ᶠ z in 𝓝 (0 : V × ℂ), ∀ i,
        f i (L z) = (P i).unit z * polynomialFamily (c i) z := by
      filter_upwards [Filter.eventually_all.mpr (fun i => (P i).factorization)] with z hz
      intro i
      rw [polynomialFamily_pad (P i).coefficient N (hdeg i)]
      exact hz i
    obtain ⟨B, hVsub, hV, h0V⟩ := mem_nhds_iff.mp (hfa.and (hua.and (hun.and hfactor)))
    obtain ⟨E⟩ := D.of_unit_multiple B hV h0V (fun i z => f i (L z)) (fun i => (P i).unit)
      (fun i z hz => (hVsub hz).1 i) (fun i z hz => (hVsub hz).2.1 i)
      (fun i z hz => (hVsub hz).2.2.1 i) (fun i z hz => (hVsub hz).2.2.2 i)
    simpa only [map_zero] using E.of_linear L
  · have hzero (i : ι) : ∀ᶠ z in 𝓝 (0 : V × ℂ), f i (L z) = 0 := by
      have hi : ¬ ∀ x, (P i).coefficient (Fin.last (P i).degree) x = 1 := by
        intro h
        exact hs ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
      have hc := ((P i).monic_or_zero.resolve_left hi).2
      simpa only [polynomialFamily_eq_sum, hc, zero_mul, Finset.sum_const_zero, mul_zero] using
        (P i).factorization
    obtain ⟨D⟩ := exists_relationGenerators_of_zero (fun i z => f i (L z)) hfL hzero
    simpa only [map_zero] using D.of_linear L

/-- Oka's induction step from a base space to its product with the complex line. -/
theorem Relations.prod [FiniteDimensional ℂ V] (hbase : Relations V) : Relations (V × ℂ) := by
  intro ι _ f p hf
  have ha (i : ι) : AnalyticAt ℂ (fun z => f i (z + p)) 0 :=
    (hf i).comp_of_eq (analyticAt_id.add analyticAt_const) (zero_add p)
  obtain ⟨D⟩ := exists_relationGenerators_zero_center hbase (fun i z => f i (z + p)) ha
  simpa only [zero_add] using D.of_translation p

/-- Oka's first coherence theorem in the uniform relation form, in all finite dimensions. -/
theorem relations (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] : Relations V := by
  generalize hn : Module.finrank ℂ V = n
  induction n generalizing V with
  | zero =>
    have : Subsingleton V := Module.finrank_zero_iff.mp hn
    intro κ _ g
    exact Relations.of_subsingleton g
  | succ n ih =>
    let L : ((Fin n → ℂ) × ℂ) ≃L[ℂ] V :=
      ContinuousLinearEquiv.ofFinrankEq (by simp [hn, Module.finrank_prod])
    have hbase : Relations (Fin n → ℂ) := by
      intro κ _ g
      exact ih (Fin n → ℂ) (by simp) g
    intro κ _ g
    exact Relations.transport L (Relations.prod hbase) g

theorem exists_relationGenerators [FiniteDimensional ℂ V] (f : ι → V → ℂ) (p : V)
    (hf : ∀ i, AnalyticAt ℂ (f i) p) : Nonempty (RelationGenerators f p) :=
  relations V f p hf

theorem exists_matrixGenerators [FiniteDimensional ℂ V] (m n : ℕ)
    (A : Fin m → Fin n → V → ℂ) (p : V) (hA : ∀ r i, AnalyticAt ℂ (A r i) p) :
    Nonempty (MatrixGenerators A p) :=
  matrix_fin_of_relations (relations V) m n A p hA

/-- Arbitrary finite index types, with no ordering of the equations or unknowns. -/
theorem exists_indexedMatrixGenerators [FiniteDimensional ℂ V] {ρ : Type} [Fintype ρ]
    (A : ρ → ι → V → ℂ) (p : V) (hA : ∀ r i, AnalyticAt ℂ (A r i) p) :
    Nonempty (MatrixGenerators A p) :=
  matrix_of_relations (relations V) A p hA

end Oka
