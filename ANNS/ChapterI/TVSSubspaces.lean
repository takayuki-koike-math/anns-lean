module

public import ANNS.ChapterI.FunctionalAnalysis
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.RingTheory.SimpleModule.Rank

/-! # ANNS Mini-Exercise I.6.6: subspaces and discontinuous functionals

For (iv)–(v) we use the Appendix's actual example on `ℓ²(ℕ, ℂ)`: prescribe
`f(eₖ) = k` on the finite-support subspace, then extend algebraically. Its kernel
is a nonclosed hyperplane. The algebraic extension is a proved mathlib result,
not an external analytic assumption. Appendix pp. 820–821.
-/

@[expose] public section

open Set Module Topology

namespace ANNS.TVS

/-- The complex Hilbert sequence space used in Appendix I.6.6(iv). -/
noncomputable abbrev SequenceSpace := lp (fun _ : ℕ ↦ ℂ) 2

/-- The coordinate unit vectors in `ℓ²`. -/
noncomputable def unitVector (k : ℕ) : SequenceSpace := lp.single 2 k 1

theorem unitVector_norm (k : ℕ) : ‖unitVector k‖ = 1 := by
  simpa only [unitVector, norm_one] using
    lp.norm_single (E := fun _ : ℕ ↦ ℂ) (by norm_num : (0 : ENNReal) < 2) k (1 : ℂ)

theorem unitVector_independent : LinearIndependent ℂ unitVector := by
  let j : SequenceSpace →ₗ[ℂ] (ℕ → ℂ) :=
    { toFun := fun x ↦ x
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact LinearIndependent.of_comp j (Pi.linearIndependent_single_one ℕ ℂ)

/-- The functional constructed in the Appendix, with its prescribed values. -/
theorem exists_sequenceFunctional :
    ∃ f : SequenceSpace →ₗ[ℂ] ℂ, ∀ k : ℕ, f (unitVector k) = k := by
  let b := Basis.span unitVector_independent
  let f₀ := b.constr ℂ (fun k : ℕ ↦ (k : ℂ))
  obtain ⟨f, hf⟩ := f₀.exists_extend
  refine ⟨f, fun k ↦ ?_⟩
  have h := congrArg (fun g ↦ g (b k)) hf
  change f (b k : SequenceSpace) = f₀ (b k) at h
  have hk : f₀ (b k) = (k : ℂ) := b.constr_basis ℂ _ _
  rw [hk] at h
  simpa [b] using h

/-- Such a functional is unbounded on unit vectors and therefore discontinuous. -/
theorem sequenceFunctional_not_continuous (f : SequenceSpace →ₗ[ℂ] ℂ)
    (hf : ∀ k : ℕ, f (unitVector k) = k) : ¬ Continuous f := by
  intro hc
  let F : SequenceSpace →L[ℂ] ℂ := ⟨f, hc⟩
  obtain ⟨k, hk⟩ := exists_nat_gt ‖F‖
  have hb := F.le_opNorm (unitVector k)
  change ‖f (unitVector k)‖ ≤ ‖F‖ * ‖unitVector k‖ at hb
  rw [hf k, unitVector_norm, mul_one, Complex.norm_natCast] at hb
  exact (not_le_of_gt hk) hb

end ANNS.TVS

namespace ANNS.ChapterI

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousSMul ℂ V] [T2Space V]

/-- I.6.6(i): a finite-dimensional subspace of a Hausdorff TVS is closed. -/
theorem mini_6_6_i (A : Submodule ℂ V) [FiniteDimensional ℂ A] :
    IsClosed (A : Set V) := A.isClosed_of_finiteDimensional

/-- I.6.6(ii): a compact Hausdorff complex TVS has dimension zero. -/
theorem mini_6_6_ii [CompactSpace V] : finrank ℂ V = 0 := by
  let := theorem_6_4_iii (V := V)
  by_contra hn
  let i : Fin (finrank ℂ V) := ⟨0, Nat.pos_of_ne_zero hn⟩
  let b := finBasis ℂ V
  let f := b.coord i
  have hs : Function.Surjective f := by
    intro z
    exact ⟨z • b i, by simp [f]⟩
  have hc : IsCompact (Set.univ : Set ℂ) := by
    simpa only [Set.image_univ, hs.range_eq] using
      isCompact_univ.image f.continuous_of_finiteDimensional
  exact noncompact_univ ℂ hc

omit [T2Space V] in
/-- I.6.6(iii): a codimension-one subspace is closed or dense. -/
theorem mini_6_6_iii (A : Submodule ℂ V) (hA : finrank ℂ (V ⧸ A) = 1) :
    IsClosed (A : Set V) ∨ Dense (A : Set V) :=
  A.isClosed_or_dense_of_isCoatom
    (isSimpleModule_iff_isCoatom.mp (isSimpleModule_iff_finrank_eq_one.mpr hA))

/-- I.6.6(iv): an explicit Hilbert-space example of a discontinuous linear functional. -/
theorem mini_6_6_iv : ∃ f : TVS.SequenceSpace →ₗ[ℂ] ℂ, ¬ Continuous f := by
  obtain ⟨f, hf⟩ := TVS.exists_sequenceFunctional
  exact ⟨f, TVS.sequenceFunctional_not_continuous f hf⟩

/-- I.6.6(v): a nonclosed codimension-one subspace of `ℓ²(ℕ, ℂ)`. -/
theorem mini_6_6_v : ∃ A : Submodule ℂ TVS.SequenceSpace,
    finrank ℂ (TVS.SequenceSpace ⧸ A) = 1 ∧ ¬ IsClosed (A : Set TVS.SequenceSpace) := by
  obtain ⟨f, hf⟩ := TVS.exists_sequenceFunctional
  have hs : Function.Surjective f := by
    intro z
    refine ⟨z • TVS.unitVector 1, ?_⟩
    simp [hf]
  refine ⟨f.ker, ?_, fun hc ↦ TVS.sequenceFunctional_not_continuous f hf
    (f.continuous_iff_isClosed_ker.mpr hc)⟩
  rw [(f.quotKerEquivOfSurjective hs).finrank_eq, finrank_self]

end ANNS.ChapterI
