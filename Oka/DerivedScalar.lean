module

public import Oka.DerivedSequence

/-! An additive functor respecting a scalar action also respects that action in all derived degrees. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category
open scoped Classical
namespace Oka.Grauert.Horseshoe
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
universe v u
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {S : ShortComplex C} {A Z : C}
variable {D : Type*} [Category* D] [Abelian D]
variable [HasInjectiveResolutions C]


open HomologicalComplex

theorem derived_zero (F : C ⥤ D) [F.Additive] (n : ℕ) (M N : C) :
    (F.rightDerived n).map (0 : M ⟶ N) = 0 := by
  rw [F.rightDerived_map_eq n _ (P := injectiveResolution M) (Q := injectiveResolution N)
    0 (by simp)]
  simp

theorem scalar_homology (r : ∀ M : D, M ⟶ M)
    (nat : ∀ {M N : D} (u : M ⟶ N), r M ≫ u = u ≫ r N)
    {K : CochainComplex D ℕ} (φ : K ⟶ K) (n : ℕ) (e : φ.f n = r (K.X n)) :
    homologyMap φ n = r (K.homology n) := by
  have h : cyclesMap φ n = r (K.cycles n) := by
    rw [← cancel_mono (K.iCycles n),cyclesMap_i,e,nat]
  rw [← cancel_epi (K.homologyπ n),homologyπ_naturality,h,nat]

theorem scalar_derived (F : C ⥤ D) [F.Additive]
    (s : ∀ M : C, M ⟶ M)
    (ns : ∀ {M N : C} (u : M ⟶ N), s M ≫ u = u ≫ s N)
    (r : ∀ M : D, M ⟶ M)
    (nr : ∀ {M N : D} (u : M ⟶ N), r M ≫ u = u ≫ r N)
    (compat : ∀ M, F.map (s M) = r (F.obj M)) (M : C) (n : ℕ) :
    (F.rightDerived n).map (s M) = r ((F.rightDerived n).obj M) := by
  let J := injectiveResolution M
  let φ : J.cocomplex ⟶ J.cocomplex := HomologicalComplex.Hom.mk
    (fun i => s (J.cocomplex.X i)) (fun _ _ _ => ns _)
  let a := (J.isoRightDerivedObj F n).hom
  let ψ := (F.mapHomologicalComplex (ComplexShape.up ℕ)).map φ
  have h : (F.rightDerived n).map (s M) ≫ a = a ≫ homologyMap ψ n :=
    InjectiveResolution.isoRightDerivedObj_hom_naturality (s M) J J φ (ns _).symm F n
  rw [← cancel_mono a,h,scalar_homology r nr ψ n (compat _),nr]
  rfl

end Oka.Grauert.Horseshoe
