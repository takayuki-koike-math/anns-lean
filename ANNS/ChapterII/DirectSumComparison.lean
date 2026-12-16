module

public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.Grp.Biproducts
public import Mathlib.Algebra.DirectSum.Module

/-! # ANNS II.3.33. Coproducts, the canonical injection and biproducts -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits DirectSum

namespace ANNS.ChapterII

universe u v w

variable {R : Type u} [Ring R] {I : Type v}

def example_3_33_prod (M : I → ModuleCat.{v} R) :
    ∏ᶜ M ≅ ModuleCat.of R (∀ i, M i) :=
  ModuleCat.piIsoPi M

def example_3_33_sum [DecidableEq I] (M : I → ModuleCat.{v} R) :
    ∐ M ≅ ModuleCat.of R (⨁ i, M i) :=
  ModuleCat.coprodIsoDirectSum M

def example_3_33_inclusion (R : Type u) [Ring R] (M : I → Type w)
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] :
    (⨁ i, M i) →ₗ[R] ∀ i, M i := DFinsupp.coeFnLinearMap R

section

variable (R : Type u) [Ring R] (M : I → Type w)
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]

theorem example_3_33_injective : Function.Injective (example_3_33_inclusion R M) :=
  fun _ _ h ↦ DFinsupp.ext (congrFun h)

theorem example_3_33_range (x : ∀ i, M i) :
    x ∈ LinearMap.range (example_3_33_inclusion R M) ↔ {i | x i ≠ 0}.Finite := by
  classical
  constructor
  · rintro ⟨f,rfl⟩
    exact DFinsupp.finite_support f
  · intro h
    refine ⟨⟨x,Trunc.mk ⟨h.toFinset.val,fun i ↦ ?_⟩⟩, rfl⟩
    by_cases hx : x i = 0
    · exact Or.inr hx
    · exact Or.inl (show i ∈ h.toFinset from h.mem_toFinset.mpr hx)

theorem example_3_33_bijective [Finite I] :
    Function.Bijective (example_3_33_inclusion R M) := by
  let _ := Fintype.ofFinite I
  exact (DirectSum.linearEquivFunOnFintype R I M).bijective

end

def example_3_33_biproduct [Finite I] (M : I → ModuleCat.{v} R) : ∐ M ≅ ∏ᶜ M :=
  (biproduct.isoCoproduct M).symm ≪≫ biproduct.isoProduct M

def example_3_33_ab [Finite I] (M : I → AddCommGrpCat.{v}) : ∐ M ≅ ∏ᶜ M :=
  (biproduct.isoCoproduct M).symm ≪≫ biproduct.isoProduct M

end ANNS.ChapterII
