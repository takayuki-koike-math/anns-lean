module

public import ANNS.ChapterI.IntegralElimination

/-! # Linear Noether normalization over an infinite field

The induction retains membership in the linear span of the original variables.
It therefore proves the linear refinement missing from general normalization.
-/

@[expose] public noncomputable section

namespace ANNS.LinearNormalization

open MvPolynomial Ideal

variable {K : Type*} [Field K]

/-- The span of the specified residue-class generators. -/
def variableSpan (n : ℕ) (I : Ideal (MvPolynomial (Fin n) K)) :
    Submodule K (MvPolynomial (Fin n) K ⧸ I) :=
  Submodule.span K (Set.range fun i => Ideal.Quotient.mk I (X i))

/-- Each remaining generator in a linear elimination belongs to the original span. -/
theorem elimination_mem_variableSpan {n : ℕ} (c : Fin (n + 1) → K) (hc : c 0 ≠ 0)
    (I : Ideal (MvPolynomial (Fin (n + 1)) K)) (i : Fin n) :
    elimination (coordinateEquiv c hc) I (X i) ∈ variableSpan (n + 1) I := by
  rw [elimination_X]
  rw [show (coordinateEquiv c hc).symm (X i.succ) =
      X i.succ + inverseCoefficients c i.succ • X 0 by simp [coordinateEquiv, coordinateMap]]
  change (Ideal.Quotient.mkₐ K I)
    (X i.succ + inverseCoefficients c i.succ • X 0) ∈ variableSpan (n + 1) I
  rw [map_add, map_smul]
  exact Submodule.add_mem _ (Submodule.subset_span ⟨i.succ, rfl⟩)
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))

variable [Infinite K]

/-- Linear normalization for every nonzero quotient of a polynomial algebra. -/
theorem quotient_normalization (n : ℕ) (I : Ideal (MvPolynomial (Fin n) K)) (hI : I ≠ ⊤) :
    ∃ d ≤ n, ∃ g : MvPolynomial (Fin d) K →ₐ[K] (MvPolynomial (Fin n) K ⧸ I),
      Function.Injective g ∧ g.IsIntegral ∧ ∀ i, g (X i) ∈ variableSpan n I := by
  induction n with
  | zero =>
    obtain ⟨d, hd, g, hg, hi⟩ := exists_integral_inj_algHom_of_quotient I hI
    have hd0 : d = 0 := Nat.eq_zero_of_le_zero hd
    subst d
    exact ⟨0, le_rfl, g, hg, hi, fun i => Fin.elim0 i⟩
  | succ n ih =>
    have : Nontrivial (MvPolynomial (Fin (n + 1)) K ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
    by_cases hzero : I = ⊥
    · have hb : Function.Bijective (Ideal.Quotient.mkₐ K I) :=
        (Ideal.Quotient.mk_bijective_iff_eq_bot I).mpr hzero
      exact ⟨n + 1, le_rfl, Ideal.Quotient.mkₐ K I, hb.1,
        RingHom.isIntegral_of_surjective _ hb.2, fun i => Submodule.subset_span ⟨i, rfl⟩⟩
    · obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hzero
      obtain ⟨c, hc, hcf⟩ := exists_good_direction f hf0
      let e := coordinateEquiv c hc
      let u := elimination e I
      have hu : u.IsIntegral := elimination_isIntegral e I f hf
        (coordinate_leadingCoeff_isUnit f c hcf)
      let φ := Ideal.kerLiftAlg u
      obtain ⟨d, hd, g, hg, hi, hs⟩ := ih (RingHom.ker u) (RingHom.ker_ne_top u)
      refine ⟨d, hd.trans (Nat.le_succ n), φ.comp g,
        (Ideal.kerLiftAlg_injective u).comp hg, ?_, ?_⟩
      · exact hi.trans g.toRingHom φ.toRingHom hu.kerLift
      · intro i
        have hmap : (variableSpan n (RingHom.ker u)).map φ.toLinearMap ≤
            variableSpan (n + 1) I := by
          rw [variableSpan, Submodule.map_span, Submodule.span_le]
          rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
          exact elimination_mem_variableSpan c hc I j
        exact hmap ⟨g (X i), hs i, rfl⟩

/-- Linear normalization for a given finite algebra-generating family.
The linear-span condition records dependence on precisely that family. -/
theorem normalization_of_surjective {R : Type*} [CommRing R] [Nontrivial R] [Algebra K R]
    (n : ℕ) (q : MvPolynomial (Fin n) K →ₐ[K] R) (hq : Function.Surjective q) :
    ∃ d ≤ n, ∃ g : MvPolynomial (Fin d) K →ₐ[K] R,
      Function.Injective g ∧ g.IsIntegral ∧
        ∀ i, g (X i) ∈ Submodule.span K (Set.range fun j => q (X j)) := by
  let e := Ideal.quotientKerAlgEquivOfSurjective hq
  obtain ⟨d, hd, g, hg, hi, hs⟩ := quotient_normalization n (RingHom.ker q) (RingHom.ker_ne_top q)
  refine ⟨d, hd, e.toAlgHom.comp g, e.injective.comp hg, ?_, ?_⟩
  · exact hi.trans g.toRingHom e.toRingHom
      (RingHom.isIntegral_of_surjective e.toRingHom e.surjective)
  · intro i
    have hmap : (variableSpan n (RingHom.ker q)).map e.toLinearMap ≤
        Submodule.span K (Set.range fun j => q (X j)) := by
      rw [variableSpan, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      exact Submodule.subset_span ⟨j, rfl⟩
    exact hmap ⟨g (X i), hs i, rfl⟩

end ANNS.LinearNormalization
