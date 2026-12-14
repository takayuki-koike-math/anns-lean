module

public import ANNS.ChapterI.PrincipalExt
public import ANNS.ChapterI.ExtFiniteSums
public import ANNS.ChapterI.TorsionEquivalences
public import Mathlib.RingTheory.Int.Basic

/-! # ANNS I.5.6: Ext¹ of a finitely generated abelian group

The proof follows Appendix pp. 816–817: decompose into a finite free summand
and cyclic torsion summands, use projective vanishing on the free summand,
and compute each cyclic summand by its rank-one free presentation.
The resulting isomorphism is intentionally noncanonical.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Abelian

namespace ANNS.ChapterI

/-- I.5.6, generalized to a finitely generated module over a PID.
The coefficient ring and module are taken in `Type`, as in the integer specialization. -/
theorem miniExercise_5_6_pid (R M : Type) [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [AddCommGroup M] [Module R M] [Module.Finite R M] :
    Nonempty (Ext (ModuleCat.of R M) (ModuleCat.of R R) 1 ≃+ Submodule.torsion R M) := by
  classical
  obtain ⟨n, ι, fin, p, hp, e, ⟨q⟩⟩ := Module.equiv_free_prod_directSum R M
  let := fin
  let r : ι → R := fun i => p i ^ e i
  have hr : ∀ i, r i ≠ 0 := fun i => pow_ne_zero _ (hp i).ne_zero
  let T := ∀ i, R ⧸ Ideal.span {r i}
  let F := Fin n →₀ R
  let q' : M ≃ₗ[R] F × T := q.trans
    ((LinearEquiv.refl R F).prodCongr DFinsupp.linearEquivFunOnFintype)
  let Z := ModuleCat.of R R
  have : Subsingleton (Ext (ModuleCat.of R F) Z 1) :=
    Ext.subsingleton_of_projective (ModuleCat.of R F) Z 0
  let : Unique (Ext (ModuleCat.of R F) Z 1) := ⟨⟨0⟩, fun _ => Subsingleton.elim _ _⟩
  let e₁ := (ExtFiniteSums.congrLeft q'.toModuleIso Z 1).trans
    (ExtFiniteSums.prod (ModuleCat.of R F) (ModuleCat.of R T) Z 1)
  let e₂ : (Ext (ModuleCat.of R F) Z 1 × Ext (ModuleCat.of R T) Z 1) ≃+
      Ext (ModuleCat.of R T) Z 1 := AddEquiv.prodComm.trans AddEquiv.prodUnique
  let e₃ := ExtFiniteSums.pi (fun i => ModuleCat.of R (R ⧸ Ideal.span {r i})) Z 1
  let e₄ : (∀ i, Ext (ModuleCat.of R (R ⧸ Ideal.span {r i})) Z 1) ≃+ T :=
    AddEquiv.piCongrRight (fun i =>
      (PrincipalQuotient.extOneEquiv (r i) (mem_nonZeroDivisors_iff_ne_zero.mpr (hr i))).toAddEquiv)
  let e₅ : Submodule.torsion R M ≃ₗ[R] T :=
    (TorsionEquivalences.congr q').trans
      (TorsionEquivalences.prodTorsionFree (TorsionEquivalences.piCyclicIsTorsion r hr))
  exact ⟨e₁.trans (e₂.trans (e₃.trans (e₄.trans e₅.toAddEquiv.symm)))⟩

/-- I.5.6: `Ext¹_ℤ(A,ℤ)` is (noncanonically) isomorphic to the torsion subgroup
of any finitely generated abelian group `A`. -/
theorem miniExercise_5_6 (A : Type) [AddCommGroup A] [Module.Finite ℤ A] :
    Nonempty (Ext (ModuleCat.of ℤ A) (ModuleCat.of ℤ ℤ) 1 ≃+ Submodule.torsion ℤ A) :=
  miniExercise_5_6_pid ℤ A

end ANNS.ChapterI
