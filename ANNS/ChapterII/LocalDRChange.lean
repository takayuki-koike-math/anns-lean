module

public import ANNS.ChapterII.DerivedChangeResolution
public import ANNS.ChapterII.LocalDRNaturality

/-! # ANNS II.3.65, II.3.73. Change of the sections functor on an actual complex of vector spaces. -/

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
variable {D : Diagram E X} {A : SheafOfModules.{0} (Coeff X)}
    {a : A ⟶ D.K.X 0}
    {T T' : SheafOfModules.{0} (Coeff X) ⥤ ModuleCat.{0} (RingOf X)}
    [T.Additive] [T'.Additive] [PreservesFiniteLimits T] [PreservesFiniteLimits T']
    (h : IsAcyclicResolution T D.K a) (k : IsAcyclicResolution T' D.K a)
    (τ : T ⟶ T')

def change (D : Diagram E X) (τ : T ⟶ T') : D.sectionsℂ T ⟶ D.sectionsℂ T' :=
  ((toComplex X).mapHomologicalComplex _).map (DerivedChange.cochain τ D.K)

theorem base_change (q : ℕ) :
    (toComplex X).map ((NatTrans.rightDerived τ q).app A) ≫ (base k q).hom =
      (base h q).hom ≫ homologyMap (D.change τ) q := by
  have he := ResolutionSign.canonical_change τ h k q
  have hn := ShortComplex.mapHomologyIso_inv_naturality
    ((shortComplexFunctor _ _ q).map (DerivedChange.cochain τ D.K)) (toComplex X)
  unfold base
  simp only [Iso.trans_hom,CategoryTheory.Functor.mapIso_hom,Iso.symm_hom]
  rw [← CategoryTheory.Functor.map_comp_assoc,he,CategoryTheory.Functor.map_comp,
    Category.assoc,Category.assoc]
  exact congrArg (fun t ↦ (toComplex X).map (ResolutionSign.canonical T h q).hom ≫ t) hn

open NonnegativeCohomology
variable {C L : ℕ → Type} [∀ n, AddCommGroup (C n)] [∀ n, Module ℂ (C n)]
    [∀ n, AddCommGroup (L n)] [∀ n, Module ℂ (L n)]
    {δ : ∀ n, C n →ₗ[ℂ] C (n+1)} (sq : ∀ n x, δ (n+1) (δ n x) = 0)
    {ε : ∀ n, L n →ₗ[ℂ] L (n+1)} (sq' : ∀ n x, ε (n+1) (ε n x) = 0)
    (f : ∀ n, C n →ₗ[ℂ] L n) (hf : ∀ n x, f (n+1) (δ n x) = ε n (f n x))


variable (m : D.Model T δ) (l : D.Model T' ε)
    (comm : ∀ n (s : (toComplex X).obj (T.obj (D.w n).term)),
      f n (m.e n s) = l.e n ((toComplex X).map (τ.app (D.w n).term) s))

include comm in
omit [PreservesFiniteLimits T] [PreservesFiniteLimits T'] in
theorem Model.change_square :
    (m.iso sq).hom ≫ concreteMap δ sq ε sq' f hf = D.change τ ≫ (l.iso sq').hom := by
  apply HomologicalComplex.hom_ext
  intro n
  exact ConcreteCategory.hom_ext _ _ (comm n)

include comm in
theorem Model.change_natural (q : ℕ) (x : (toComplex X).obj ((T.rightDerived q).obj A)) :
    l.compare sq' k q ((toComplex X).map ((NatTrans.rightDerived τ q).app A) x) =
    cohomologyMap δ sq ε sq' f hf q (m.compare sq h q x) := by
  have he : (toComplex X).map ((NatTrans.rightDerived τ q).app A) ≫
      (base k q).hom ≫ homologyMap (l.iso sq').hom q =
      (base h q).hom ≫ homologyMap (m.iso sq).hom q ≫
        homologyMap (concreteMap δ sq ε sq' f hf) q := by
    rw [← Category.assoc,base_change h k τ,Category.assoc,← homologyMap_comp,
      ← homologyMap_comp,Model.change_square τ sq sq' f hf m l comm]
  exact (congrArg (homologyEquiv ε sq' q) (ConcreteCategory.congr_hom he x)).trans
    (concreteMap_natural δ sq ε sq' f hf q _)

end Diagram

end ANNS.ChapterII.LocalDeRham
