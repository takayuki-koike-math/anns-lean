module

public import Oka.FibreDimensionPowers

/-! Comparing finite colengths by inclusion of ideals, with explicit coefficient maps. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.FibreDimension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf AnalyticSpace StalkRing RegularSequence
variable {X Y Z : AnalyticSpace} {I J : Type} [Fintype I] [Fintype J]
variable {W : AnalyticSpace} {x : X} {y : Y} {z : Z} {w : W}
variable {k n d m : ℕ} {P Q : ClosedIdeal X} {f : X ⟶ Y}

variable {R S : Type} [CommRing R] [CommRing S]
variable {c : ℂ →+* R} {b : ℂ →+* S} {A B : Ideal R}

/-- The complex dimension of the quotient is finite and equal to n. -/
def Colength (c : ℂ →+* R) (A : Ideal R) (n : ℕ) : Prop :=
  let _ := c.toAlgebra
  FiniteDimensional ℂ (R ⧸ A) ∧ Module.finrank ℂ (R ⧸ A) = n

theorem Colength.anti (h : Colength c A n) (g : Colength c B m) (l : A ≤ B) : m ≤ n := by
  let _ := c.toAlgebra
  let _ : FiniteDimensional ℂ (R ⧸ A) := h.1
  rw [← h.2,← g.2]
  exact LinearMap.finrank_le_finrank_of_surjective
    (f := (Ideal.Quotient.factorₐ ℂ l).toLinearMap) (Ideal.Quotient.factor_surjective l)

theorem Colength.strict (h : Colength c A n) (g : Colength c B m) (l : A < B) : m < n := by
  let _ := c.toAlgebra
  let _ : FiniteDimensional ℂ (R ⧸ A) := h.1
  let _ : FiniteDimensional ℂ (R ⧸ B) := g.1
  refine lt_of_le_of_ne (h.anti g l.le) (fun e => l.not_ge ?_)
  let f := (Ideal.Quotient.factorₐ ℂ l.le).toLinearMap
  have i : Function.Injective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (h.2.trans (e.symm.trans g.2.symm))).mpr (Ideal.Quotient.factor_surjective l.le)
  intro r hr
  exact Ideal.Quotient.eq_zero_iff_mem.mp
    (i ((show f (Ideal.Quotient.mk A r) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hr).trans
      (map_zero _).symm))

theorem equiv_quotients {V D E : Type} [AddCommGroup V] [AddCommGroup D] [AddCommGroup E]
    [Module ℂ V] [Module ℂ D] [Module ℂ E] (f : V →ₗ[ℂ] D) (g : V →ₗ[ℂ] E)
    (u : Function.Surjective f) (v : Function.Surjective g) (e : ∀ x, f x = 0 ↔ g x = 0) :
    Nonempty (D ≃ₗ[ℂ] E) := by
  have k : LinearMap.ker f = LinearMap.ker g := by ext x; exact e x
  exact ⟨(f.quotKerEquivOfSurjective u).symm.trans
    ((Submodule.quotEquivOfEq _ _ k).trans (g.quotKerEquivOfSurjective v))⟩

theorem Colength.comap {C : Ideal S} (g : Colength b C n) (f : R →+* S)
    (p : Function.Surjective f) (e : ∀ z, f (c z) = b z) :
    Colength c (Ideal.comap f C) n := by
  let _ := c.toAlgebra
  let _ := b.toAlgebra
  let F : R →ₐ[ℂ] S := { f with commutes' := e }
  let q := (Ideal.Quotient.mkₐ ℂ (Ideal.comap f C)).toLinearMap
  let t := ((Ideal.Quotient.mkₐ ℂ C).comp F).toLinearMap
  have l (x : R) : q x = 0 ↔ t x = 0 :=
    by
      change Ideal.Quotient.mk (Ideal.comap f C) x = 0 ↔ Ideal.Quotient.mk C (f x) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_comap]
  obtain ⟨w⟩ := equiv_quotients q t (Ideal.Quotient.mk_surjective)
    (Ideal.Quotient.mk_surjective.comp p) l
  let _ : FiniteDimensional ℂ (S ⧸ C) := g.1
  exact ⟨Module.Finite.of_surjective w.symm.toLinearMap w.symm.surjective,w.finrank_eq.trans g.2⟩
end Oka.Grauert.AnalyticSpace.FibreDimension
