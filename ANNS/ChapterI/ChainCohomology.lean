module

public import ANNS.ChapterI.DualHomologyInjective
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Category.ModuleCat.Abelian

/-! # Cochains dual to an actual chain complex

The evaluation map and its isomorphism for Baer coefficients are tied to
mathlib's categorical homology, over an arbitrary commutative ring.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory

namespace ANNS.ChainCohomology

universe u v
variable {R : Type u} [CommRing R] (K : ChainComplex (ModuleCat.{v} R) ℕ)

theorem boundary_comp (q : ℕ) : (K.sc q).g.hom.comp (K.sc q).f.hom = 0 :=
  ModuleCat.hom_ext_iff.mp (K.sc q).zero

abbrev cohomology (M : Type*) [AddCommGroup M] [Module R M] (q : ℕ) :=
  DualHomology.Dual (M := M) (K.sc q).f.hom (K.sc q).g.hom (boundary_comp K q)

def homologyQuotientEquiv (q : ℕ) : K.homology q ≃ₗ[R]
    DualHomology.Homology (K.sc q).f.hom (K.sc q).g.hom (boundary_comp K q) :=
  (K.sc q).moduleCatHomologyIso.toLinearEquiv

def evaluation (M : Type*) [AddCommGroup M] [Module R M] (q : ℕ) :
    cohomology K M q →ₗ[R] (K.homology q →ₗ[R] M) :=
  (homologyQuotientEquiv K q).toLinearMap.lcomp R M ∘ₗ
    DualHomology.iota (M := M) (K.sc q).f.hom (K.sc q).g.hom (boundary_comp K q)

def equivalenceOfBaer (M : Type*) [AddCommGroup M] [Module R M]
    (hM : Module.Baer R M) (q : ℕ) :
    cohomology K M q ≃ₗ[R] (K.homology q →ₗ[R] M) :=
  (DualHomology.equivalenceOfBaer (M := M) (K.sc q).f.hom (K.sc q).g.hom
    (boundary_comp K q) hM).trans
    (LinearEquiv.arrowCongr (homologyQuotientEquiv K q).symm (LinearEquiv.refl R M))

theorem equivalenceOfBaer_toLinearMap (M : Type*) [AddCommGroup M] [Module R M]
    (hM : Module.Baer R M) (q : ℕ) :
    (equivalenceOfBaer K M hM q).toLinearMap = evaluation K M q := rfl

end ANNS.ChainCohomology
