module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Algebra.Module.PID

/-! # Torsion-submodule equivalences for Appendix I.5.6 -/

@[expose] public section

noncomputable section

namespace ANNS.TorsionEquivalences

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N]

/-- A linear isomorphism restricts to an isomorphism on torsion submodules. -/
def congr (e : M ≃ₗ[R] N) : Submodule.torsion R M ≃ₗ[R] Submodule.torsion R N := by
  apply LinearEquiv.ofSubmodules e
  ext y
  constructor
  · rintro ⟨x, ⟨r, hr⟩, rfl⟩
    refine ⟨r, ?_⟩
    change (r : R) • e x = 0
    change (r : R) • x = 0 at hr
    rw [← e.map_smul, hr, map_zero]
  · rintro ⟨r, hr⟩
    refine ⟨e.symm y, ⟨r, ?_⟩, e.apply_symm_apply y⟩
    change (r : R) • e.symm y = 0
    change (r : R) • y = 0 at hr
    rw [← e.symm.map_smul, hr, map_zero]

variable [IsDomain R]

/-- A torsion-free summand contributes nothing to the torsion submodule of a product. -/
def prodTorsionFree [Module.IsTorsionFree R M] (hN : Module.IsTorsion R N) :
    Submodule.torsion R (M × N) ≃ₗ[R] N where
  toFun x := x.1.2
  invFun y := ⟨(0, y), by
    obtain ⟨r, hr⟩ := hN (x := y)
    exact ⟨r, by ext <;> simp [hr]⟩⟩
  left_inv x := by
    apply Subtype.ext
    have hx : x.1.1 = 0 := by
      obtain ⟨r, hr⟩ := x.2
      have hzero : (r : R) • x.1.1 = 0 := congrArg Prod.fst hr
      exact (smul_eq_zero.mp hzero).resolve_left (mem_nonZeroDivisors_iff_ne_zero.mp r.2)
    exact Prod.ext hx.symm rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

open scoped BigOperators

/-- A finite product of nonzero principal quotients is a torsion module. -/
theorem piCyclicIsTorsion {ι : Type*} [Fintype ι] (r : ι → R) (hr : ∀ i, r i ≠ 0) :
    Module.IsTorsion R (∀ i, R ⧸ Ideal.span {r i}) := by
  classical
  intro x
  refine ⟨⟨∏ i, r i, mem_nonZeroDivisors_iff_ne_zero.mpr
    (Finset.prod_ne_zero_iff.mpr (fun i _ => hr i))⟩, ?_⟩
  ext i
  have hi : r i • x i = 0 :=
    ((Module.isTorsionBy_quotient_iff (Ideal.span {r i}) (r i)).mpr
      (fun a => Ideal.mem_span_singleton.mpr ⟨a, rfl⟩)) (x := x i)
  obtain ⟨a, ha⟩ := Finset.dvd_prod_of_mem r (Finset.mem_univ i)
  change (∏ j, r j) • x i = 0
  rw [ha, mul_comm (r i) a, mul_smul, hi, smul_zero]

end ANNS.TorsionEquivalences
