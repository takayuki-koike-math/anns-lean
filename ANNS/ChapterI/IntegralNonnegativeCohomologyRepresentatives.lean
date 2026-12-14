module

public import ANNS.ChapterI.ModuleHomologyRepresentatives
public import ANNS.ChapterI.IntegralNonnegativeCohomologyHomology

/-! # Actual representatives of nonnegative cochain homology

The existing standard homology isomorphism sends the actual categorical
class of a closed element to its kernel/image quotient class, including
degree zero. This identifies maps computed using mathlib's connecting
morphism with maps on the explicit quotient used by integration.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open CategoryTheory

namespace ANNS.Integral.NonnegativeCohomology

universe u
variable {C : ℕ → Type u} [∀ n,AddCommGroup (C n)]
    (δ : ∀ n,C n →ₗ[ℤ] C (n+1)) (hδ : ∀ n x,δ (n+1) (δ n x)=0)

def homologyClass (n : ℕ) (a : cycles δ n) : (complex δ hδ).homology n :=
  ((complex δ hδ).homologyπ n).hom ((complex δ hδ).cyclesMk a.val (n+1)
    (CochainComplex.next ℕ n) (by
      simp only [complex,CochainComplex.of_d]
      exact a.property))

theorem homologyEquiv_homologyClass (n : ℕ) (a : cycles δ n) :
    homologyEquiv δ hδ n (homologyClass δ hδ n a)=classOf δ hδ n a := by
  cases n with
  | zero =>
    let S : ShortComplex (ModuleCat.{u} ℤ) :=
      ShortComplex.moduleCatMk (0 : C 0 →ₗ[ℤ] C 0) (δ 0) (by simp)
    let eS : (complex δ hδ).sc' 0 0 1 ≅ S :=
      ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
        (by simp [S,complex,HomologicalComplex.sc',HomologicalComplex.shortComplexFunctor',CochainComplex.of.d])
        (by simp [S,complex,HomologicalComplex.sc',HomologicalComplex.shortComplexFunctor',CochainComplex.of.d])
    have hr : S.moduleCatToCycles.range=boundaries δ hδ 0 := by
      apply le_antisymm _ bot_le
      rintro _ ⟨x,rfl⟩
      exact Subtype.ext rfl
    have hq := ModuleHomologyRepresentatives.quotientIso_cyclesMk (complex δ hδ)
      0 0 1 CochainComplex.prev_nat_zero (CochainComplex.next ℕ 0) S eS a.val
      (by simp only [complex]; exact a.property) a rfl
    change (Submodule.quotEquivOfEq _ _ hr)
      ((ModuleHomologyRepresentatives.quotientIso (complex δ hδ) 0 0 1
        CochainComplex.prev_nat_zero (CochainComplex.next ℕ 0) S eS).hom.hom
          (homologyClass δ hδ 0 a))=classOf δ hδ 0 a
    rw [show (ModuleHomologyRepresentatives.quotientIso (complex δ hδ) 0 0 1
      CochainComplex.prev_nat_zero (CochainComplex.next ℕ 0) S eS).hom.hom
        (homologyClass δ hδ 0 a)=Submodule.Quotient.mk a from hq]
    rfl
  | succ n =>
    let S : ShortComplex (ModuleCat.{u} ℤ) :=
      ShortComplex.moduleCatMk (δ n) (δ (n+1)) (by
        apply LinearMap.ext
        exact hδ n)
    let eS : (complex δ hδ).sc' n (n+1) (n+1+1) ≅ S :=
      ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
        (by simp [S,complex,HomologicalComplex.sc',HomologicalComplex.shortComplexFunctor',CochainComplex.of_d])
        (by simp [S,complex,HomologicalComplex.sc',HomologicalComplex.shortComplexFunctor',CochainComplex.of_d])
    exact ModuleHomologyRepresentatives.quotientIso_cyclesMk (complex δ hδ)
      n (n+1) (n+1+1) (CochainComplex.prev_nat_succ n) (CochainComplex.next ℕ (n+1)) S eS a.val
      (by simp only [complex,CochainComplex.of_d]; exact a.property) a rfl

theorem homologyClass_surjective (n : ℕ) : Function.Surjective (homologyClass δ hδ n) := by
  intro x
  obtain ⟨a,ha⟩ := (boundaries δ hδ n).mkQ_surjective (homologyEquiv δ hδ n x)
  refine ⟨a,(homologyEquiv δ hδ n).injective ?_⟩
  rw [homologyEquiv_homologyClass]
  exact ha

end ANNS.Integral.NonnegativeCohomology
