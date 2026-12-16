module

public import ANNS.ChapterII.LocalDRCompare
public import ANNS.ChapterI.NonnegativeCohomologyRepresentatives
public import ANNS.ChapterI.NonnegativeCohomologyMaps

/-! # ANNS II.3.65, II.3.73. Functoriality on actual cohomology classes. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham

open NonnegativeCohomology
variable {C L : ℕ → Type} [∀ n, AddCommGroup (C n)] [∀ n, Module ℂ (C n)]
    [∀ n, AddCommGroup (L n)] [∀ n, Module ℂ (L n)]
    (δ : ∀ n, C n →ₗ[ℂ] C (n+1)) (sq : ∀ n x, δ (n+1) (δ n x) = 0)
    (ε : ∀ n, L n →ₗ[ℂ] L (n+1)) (sq' : ∀ n x, ε (n+1) (ε n x) = 0)
    (f : ∀ n, C n →ₗ[ℂ] L n) (hf : ∀ n x, f (n+1) (δ n x) = ε n (f n x))

def concreteMap : complex δ sq ⟶ complex ε sq' :=
  CochainComplex.ofHom (fun i ↦ ModuleCat.ofHom (f i)) (by
    intro i
    simp only [complex,CochainComplex.of_d]
    exact ConcreteCategory.hom_ext _ _ fun x ↦ (hf i x).symm)

theorem concreteMap_class (q : ℕ) (z : cycles δ q) :
    (HomologicalComplex.homologyMap (concreteMap δ sq ε sq' f hf) q).hom
      (homologyClass δ sq q z) = homologyClass ε sq' q (cyclesMap δ ε f hf q z) := by
  unfold homologyClass
  apply ModuleHomologyRepresentatives.homologyMap_cyclesMk
  rfl

theorem concreteMap_natural (q : ℕ) (x : (complex δ sq).homology q) :
    homologyEquiv ε sq' q ((HomologicalComplex.homologyMap
      (concreteMap δ sq ε sq' f hf) q).hom x) =
    cohomologyMap δ sq ε sq' f hf q (homologyEquiv δ sq q x) := by
  obtain ⟨z,rfl⟩ := homologyClass_surjective δ sq q x
  rw [concreteMap_class,homologyEquiv_homologyClass,homologyEquiv_homologyClass,
    cohomologyMap_classOf]

end ANNS.ChapterII.LocalDeRham
