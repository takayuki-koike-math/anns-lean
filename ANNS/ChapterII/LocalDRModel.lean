module

public import ANNS.ChapterII.LocalDRSupport
public import ANNS.ChapterII.ResolutionSignInjective

/-! # ANNS II.3.65, II.3.73. Canonical comparison with cohomology of a concrete complex of complex vector spaces. -/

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

variable (D : Diagram E X)

attribute [local instance] ANNS.ChapterII.sections_additive lemma_3_69

variable (T : SheafOfModules.{0} (Coeff X) ⥤ ModuleCat.{0} (RingOf X)) [T.Additive]
    {C : ℕ → Type} [∀ n, AddCommGroup (C n)] [∀ n, Module ℂ (C n)]
    (δ : ∀ n, C n →ₗ[ℂ] C (n+1)) (sq : ∀ n x, δ (n+1) (δ n x) = 0)

abbrev sections := (T.mapHomologicalComplex _).obj D.K
abbrev sectionsℂ := ((toComplex X).mapHomologicalComplex _).obj (D.sections T)

structure Model where
  e : ∀ n, (toComplex X).obj (T.obj (D.w n).term) ≃ₗ[ℂ] C n
  comm : ∀ n (s : (toComplex X).obj (T.obj (D.w n).term)),
    δ n (e n s) = e (n+1) ((toComplex X).map
      (T.map ((D.w n).map (D.w (n+1)) (D.d n))) s)

variable {D T δ}

def Model.iso (m : D.Model T δ) : D.sectionsℂ T ≅ NonnegativeCohomology.complex δ sq := by
  refine HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ (m.e n).toModuleIso) ?_
  intro i j h
  obtain rfl : i+1=j := h
  have he : (NonnegativeCohomology.complex δ sq).d i (i+1) = ModuleCat.ofHom (δ i) :=
    CochainComplex.of_d (fun n ↦ ModuleCat.of ℂ (C n)) (fun n ↦ ModuleCat.ofHom (δ n)) i
  have hd : (D.sectionsℂ T).d i (i+1) =
      (toComplex X).map (T.map ((D.w i).map (D.w (i+1)) (D.d i))) :=
    congrArg (fun f ↦ (toComplex X).map (T.map f)) (D.K_d i)
  rw [he,hd]
  exact ConcreteCategory.hom_ext _ _ (m.comm i)

def Model.homology (m : D.Model T δ) (q : ℕ) :
    (toComplex X).obj ((D.sections T).homology q) ≃ₗ[ℂ]
      NonnegativeCohomology.Cohomology δ sq q :=
  ((((D.sections T).sc q).mapHomologyIso (toComplex X)).symm ≪≫
    HomologicalComplex.homologyMapIso (m.iso sq) q).toLinearEquiv.trans
      (NonnegativeCohomology.homologyEquiv δ sq q)

variable [PreservesFiniteLimits T] {A : SheafOfModules.{0} (Coeff X)} {a : A ⟶ D.K.X 0}

def Model.compare (m : D.Model T δ) (h : IsAcyclicResolution T D.K a) (q : ℕ) :
    (toComplex X).obj ((T.rightDerived q).obj A) ≃ₗ[ℂ]
      NonnegativeCohomology.Cohomology δ sq q :=
  ((toComplex X).mapIso (ResolutionSign.canonical T h q)).toLinearEquiv.trans (m.homology sq q)

end Diagram

end ANNS.ChapterII.LocalDeRham
