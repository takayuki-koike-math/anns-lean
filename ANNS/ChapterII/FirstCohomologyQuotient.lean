module

public import ANNS.ChapterII.DerivedDimensionShift
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! # ANNS Exercise II.1(iii). First derived functor from a short exact sequence -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace ANNS.ChapterII

universe u v w z

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C]
    {R : Type w} [Ring R] (F : C ⥤ ModuleCat.{z} R) [F.Additive] [PreservesFiniteLimits F]
    {S : ShortComplex C} (hs : S.ShortExact)

theorem range_eq_ker_connecting :
    LinearMap.range (F.map S.g).hom = LinearMap.ker (connectingZero F hs).hom := by
  obtain ⟨_,h⟩ := (proposition_3_47_iii_zero F hs).2.2.1
  exact h.moduleCat_range_eq_ker

variable (ha : definition_3_48 F S.X₂)

def firstFromQuotient :
    (F.obj S.X₃ ⧸ LinearMap.range (F.map S.g).hom) ≃ₗ[R] (F.rightDerived 1).obj S.X₁ :=
  (Submodule.quotEquivOfEq _ _ (range_eq_ker_connecting F hs)).trans
    ((connectingZero F hs).hom.quotKerEquivOfSurjective
      ((ModuleCat.epi_iff_surjective _).mp (connectingZero_epi F hs ha)))

theorem firstFromQuotient_mk (x : F.obj S.X₃) :
    firstFromQuotient F hs ha (Submodule.Quotient.mk x) = connectingZero F hs x :=
  rfl

end ANNS.ChapterII
