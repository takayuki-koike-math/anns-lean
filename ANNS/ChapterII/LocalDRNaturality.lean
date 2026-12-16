module

public import ANNS.ChapterII.LocalDRRepresentatives

/-! # ANNS II.3.65, II.3.73. Naturality of the canonical derived comparison under a chain map. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham

open FunctionRegularity SheafModules
open scoped ContDiff Manifold
variable {X : TopCat.{0}} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E X] {U V W : Opens X} {P Q : LinearOpenPresheaf.{0,0} X}
variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X] [T2Space X] [SigmaCompactSpace X]

namespace Diagram
open HomologicalComplex
variable {D B : Diagram E X} {A : SheafOfModules.{0} (Coeff X)}
    {a : A ⟶ D.K.X 0} {b : A ⟶ B.K.X 0}
    {T : SheafOfModules.{0} (Coeff X) ⥤ ModuleCat.{0} (RingOf X)}
    [T.Additive] [PreservesFiniteLimits T]
    (h : IsAcyclicResolution T D.K a) (k : IsAcyclicResolution T B.K b)
    (φ : D.K ⟶ B.K) (hφ : a ≫ φ.f 0 = b)

def base (q : ℕ) :
    (toComplex X).obj ((T.rightDerived q).obj A) ≅ (D.sectionsℂ T).homology q :=
  (toComplex X).mapIso (ResolutionSign.canonical T h q) ≪≫
    (((D.sections T).sc q).mapHomologyIso (toComplex X)).symm

def secMap (T : SheafOfModules.{0} (Coeff X) ⥤ ModuleCat.{0} (RingOf X)) [T.Additive]
    (φ : D.K ⟶ B.K) : D.sectionsℂ T ⟶ B.sectionsℂ T :=
  ((toComplex X).mapHomologicalComplex _).map ((T.mapHomologicalComplex _).map φ)

include hφ in
theorem base_natural (q : ℕ) :
    (base k q).hom = (base h q).hom ≫ homologyMap (secMap T φ) q := by
  have he := ResolutionSign.canonical_naturality T h k φ (𝟙 A) (by simpa using hφ) q
  rw [CategoryTheory.Functor.map_id,Category.id_comp] at he
  have hn := ShortComplex.mapHomologyIso_inv_naturality
    ((shortComplexFunctor _ _ q).map ((T.mapHomologicalComplex _).map φ)) (toComplex X)
  unfold base
  simp only [Iso.trans_hom,CategoryTheory.Functor.mapIso_hom,Iso.symm_hom]
  rw [he,CategoryTheory.Functor.map_comp,Category.assoc,Category.assoc]
  exact congrArg (fun t ↦ (toComplex X).map (ResolutionSign.canonical T h q).hom ≫ t) hn


open NonnegativeCohomology
variable {C L : ℕ → Type} [∀ n, AddCommGroup (C n)] [∀ n, Module ℂ (C n)]
    [∀ n, AddCommGroup (L n)] [∀ n, Module ℂ (L n)]
    {δ : ∀ n, C n →ₗ[ℂ] C (n+1)} (sq : ∀ n x, δ (n+1) (δ n x) = 0)
    {ε : ∀ n, L n →ₗ[ℂ] L (n+1)} (sq' : ∀ n x, ε (n+1) (ε n x) = 0)
    (f : ∀ n, C n →ₗ[ℂ] L n) (hf : ∀ n x, f (n+1) (δ n x) = ε n (f n x))


variable (m : D.Model T δ) (l : B.Model T ε)
    (comm : ∀ n (s : (toComplex X).obj (T.obj (D.w n).term)),
      f n (m.e n s) = l.e n ((toComplex X).map (T.map (φ.f n)) s))

include comm in
omit [PreservesFiniteLimits T] in
theorem Model.square :
    (m.iso sq).hom ≫ concreteMap δ sq ε sq' f hf = secMap T φ ≫ (l.iso sq').hom := by
  apply HomologicalComplex.hom_ext
  intro n
  exact ConcreteCategory.hom_ext _ _ (comm n)

include hφ comm in
theorem Model.natural (q : ℕ) (x : (toComplex X).obj ((T.rightDerived q).obj A)) :
    l.compare sq' k q x =
    cohomologyMap δ sq ε sq' f hf q (m.compare sq h q x) := by
  have he : (base k q).hom ≫ homologyMap (l.iso sq').hom q =
      (base h q).hom ≫ homologyMap (m.iso sq).hom q ≫
        homologyMap (concreteMap δ sq ε sq' f hf) q := by
    rw [base_natural h k φ hφ,Category.assoc,← homologyMap_comp,← homologyMap_comp,
      Model.square φ sq sq' f hf m l comm]
  exact (congrArg (homologyEquiv ε sq' q) (ConcreteCategory.congr_hom he x)).trans
    (concreteMap_natural δ sq ε sq' f hf q _)

end Diagram

end ANNS.ChapterII.LocalDeRham
