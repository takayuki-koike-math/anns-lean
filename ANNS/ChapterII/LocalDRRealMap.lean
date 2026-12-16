module

public import ANNS.ChapterII.LocalDRNaturality
public import ANNS.ChapterII.DerivedAcrossRealizeIso
public import ANNS.ChapterII.AbelianSupportsVia

/-! # ANNS II.3.65, II.3.73. Compute derived comparison maps over different spaces in concrete complex vector spaces. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.Realized

open OrderedCech (AbSheaf)
open HomologicalComplex ResolutionCycles SheafModules NonnegativeCohomology
attribute [local instance] ANNS.ChapterII.sections_additive lemma_3_69 OrderedCech.Comparison.enough
variable {X Y : TopCat.{0}}
    {K : CochainComplex (AbSheaf X) ℕ} {L : CochainComplex (AbSheaf Y) ℕ}
    {A : AbSheaf X} {B : AbSheaf Y} {a : A ⟶ K.X 0} {b : B ⟶ L.X 0}
    {T : AbSheaf X ⥤ AddCommGrpCat.{0}} [T.Additive] [PreservesFiniteLimits T]
    {U : AbSheaf Y ⥤ AddCommGrpCat.{0}} [U.Additive] [PreservesFiniteLimits U]
    (h : IsAcyclicResolution T K a) (k : IsAcyclicResolution U L b)
    {C D : ℕ → Type} [∀ n, AddCommGroup (C n)] [∀ n, Module ℂ (C n)]
    [∀ n, AddCommGroup (D n)] [∀ n, Module ℂ (D n)]
    {δ : ∀ n, C n →ₗ[ℂ] C (n+1)} (sq : ∀ n x, δ (n+1) (δ n x) = 0)
    {ε : ∀ n, D n →ₗ[ℂ] D (n+1)} (sq' : ∀ n x, ε (n+1) (ε n x) = 0)


abbrev forgetℂ := forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0}

variable (i : applied forgetℂ (complex δ sq) ≅ applied T K)
    (j : applied forgetℂ (complex ε sq') ≅ applied U L)

def comparison (q : ℕ) : (T.rightDerived q).obj A ≃+ Cohomology δ sq q :=
  let e := DerivedAcross.realize h forgetℂ i q
  (AddEquiv.ofBijective e.hom.hom ((ConcreteCategory.isIso_iff_bijective e.hom).mp
    inferInstance)).trans (homologyEquiv δ sq q).toAddEquiv

theorem comparison_apply (q : ℕ) (x : (T.rightDerived q).obj A) :
    comparison h sq i q x = homologyEquiv δ sq q
      ((DerivedAcross.realize h forgetℂ i q).hom x) := rfl

variable (R : AbSheaf X ⥤ AbSheaf Y) [R.Additive] [PreservesFiniteLimits R]
    [PreservesFiniteColimits R] (α : T ⟶ R ⋙ U)
    (g : R.obj A ⟶ B) (φ : applied R K ⟶ L)
    (f : ∀ n, C n →ₗ[ℂ] D n) (hf : ∀ n x, f (n+1) (δ n x) = ε n (f n x))

theorem natural (hφ : R.map a ≫ φ.f 0 = g ≫ b)
    (ep : i.hom ≫ DerivedAcross.link R α φ =
      appliedMap forgetℂ (concreteMap δ sq ε sq' f hf) ≫ j.hom)
    (q : ℕ) (x : (T.rightDerived q).obj A) :
    comparison k sq' j q (DerivedAcross.map R α g q x) =
      cohomologyMap δ sq ε sq' f hf q (comparison h sq i q x) := by
  have he := DerivedAcross.realize_map R α h k forgetℂ i j g φ
    (concreteMap δ sq ε sq' f hf) hφ ep q
  exact (congrArg (homologyEquiv ε sq' q) (ConcreteCategory.congr_hom he x)).trans
    (concreteMap_natural δ sq ε sq' f hf q _)

end ANNS.ChapterII.LocalDeRham.Realized
