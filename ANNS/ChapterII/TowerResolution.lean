module

public import ANNS.ChapterII.TowerAcyclicLimit
public import Mathlib.Algebra.Homology.Factorizations.CM5a

/-! # ANNS II.3.119. Computation of the derived limit by termwise limits -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII

universe u

open scoped Simplicial
open _root_.AlgebraicTopology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace OrderedCech

variable {X : TopCat.{u}} {ι κ τ : Type u}

namespace Comparison

open HomologicalComplex CategoryTheory.Abelian
attribute [local instance] has_ext
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 150000

namespace Towers

attribute [local instance] enough_towers

abbrev limitsFunctor := inverseLimit.{u}.mapHomologicalComplex (ComplexShape.up ℤ)

theorem mapped_exact {S : ShortComplex ZComplex.{u}} (s : S.ShortExact)
    (h : ∀ q, ML (S.X₁.X q)) : (S.map limitsFunctor).ShortExact := by
  apply shortExact_of_degreewise_shortExact
  intro q
  have e := (shortExact_iff_degreewise_shortExact S).mp s q
  have a := (proposition_3_47_iii_zero inverseLimit e)
  exact ShortComplex.ShortExact.mk' a.2.1.choose_spec a.1 (limit_epi e (h q))

theorem iso_of_acyclic {S : ShortComplex (CochainComplex AddCommGrpCat.{u} ℤ)}
    (s : S.ShortExact) (h : S.X₃.Acyclic) : QuasiIso S.f := by
  rw [quasiIso_iff]
  intro q
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have hz (n : ℤ) := (S.X₃.exactAt_iff_isZero_homology n).mp (h n)
  have hm : Mono (homologyMap S.f q) :=
    (s.homology_exact₁ (q-1) q (by simp)).mono_g ((hz _).eq_of_src _ _)
  have he : Epi (homologyMap S.f q) :=
    (s.homology_exact₂ q).epi_f ((hz _).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

theorem preserves_resolution {K L : ZComplex.{u}} (i : K ⟶ L)
    [Mono i] [QuasiIso i] (hk : ∀ q, ML (K.X q)) (hl : ∀ q, ML (L.X q)) :
    QuasiIso (limitsFunctor.map i) := by
  let S := ShortComplex.mk i (cokernel.π i) (cokernel.condition i)
  have s : S.ShortExact := ShortComplex.ShortExact.mk'
    (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel i))
    (inferInstanceAs (Mono i)) (inferInstanceAs (Epi (cokernel.π i)))
  have ha := s.acyclic_X₃ (inferInstanceAs (QuasiIso i))
  have hc (n : ℤ) : ML (S.X₃.X n) := by
    have e : Epi (S.g.f n) := ((shortExact_iff_degreewise_shortExact S).mp s n).epi_g
    exact ml_quotient (S.g.f n) (hl n)
  exact iso_of_acyclic (mapped_exact s hk) (acyclic_limit S.X₃ ha hc)

/-- A bounded-below Mittag-Leffler complex computes the derived inverse limit:
the canonical map to the limit of a bounded-below injective replacement is a
quasi-isomorphism. -/
theorem computes_derived_limit (K : ZComplex.{u}) (n : ℤ) [K.IsStrictlyGE n]
    (h : ∀ q, ML (K.X q)) :
    ∃ (I : ZComplex.{u}) (j : K ⟶ I), Mono j ∧ QuasiIso j ∧
      (∀ q, Injective (I.X q)) ∧ I.IsStrictlyGE (n-1) ∧ QuasiIso (limitsFunctor.map j) := by
  obtain ⟨I,j,hm,hj,hI,hb⟩ :=
    CochainComplex.Plus.modelCategoryQuillen.exists_mono_quasiIso_injective K (n-1) n (by simp)
  refine ⟨I,j,hm,hj,hI,hb,preserves_resolution j h ?_⟩
  intro q
  have := hI q
  exact ml_of_surj _ (fun _ ↦ transition_surjective _ _)

end Towers

end Comparison

end OrderedCech

end ANNS.ChapterII
