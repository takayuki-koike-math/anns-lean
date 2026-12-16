module

public import ANNS.ChapterII.OpenRegularSmooth
public import ANNS.ChapterII.OpenDerivedGlobal
public import ANNS.ChapterII.FamilyMVClass

/-! # ANNS II.3.65–67. The local complex of arbitrary smooth terms computes the cohomology of the restriction. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.Diagram

open FunctionRegularity SheafModules
open scoped ContDiff Manifold
variable {X : TopCat.{0}} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E X] {U V W : Opens X} {P Q : LinearOpenPresheaf.{0,0} X}
variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X] [T2Space X] [SigmaCompactSpace X]

open OpenDerived (evaluate intrinsic asComplex localModel wholeModel Computes resMap)
open CompactMV.Intrinsic.Elements (classOf)
attribute [local instance] ANNS.ChapterII.sections_additive lemma_3_69
variable (D : Diagram E X) {F : SheafOfModules.{0} (Coeff X)} {a : F ⟶ D.K.X 0}
    (k : LocalResolution (Coeff X) (localToSmooth 𝓘(ℝ,E) X ⊤) D.K a)


include k in
theorem eval_acyclic (U : Opens X) :
    IsAcyclicResolution (evaluate (Coeff X) U) D.K a := by
  refine DerivedSquare.after_resolution _ _ (K := D.K) (a := a) ?_
  exact ⟨(D.fine_res k).mono,(D.fine_res k).first,(D.fine_res k).exact,
    fun i ↦ OpenRestriction.smooth_acyclic U 𝓘(ℝ,E) (Coeff X) (D.w i).smoothSheaf
      (localToSmooth 𝓘(ℝ,E) X ⊤)⟩

theorem computes (U : Opens X) : Computes (Coeff X) (D.fine_res k) U :=
  OpenDerived.computes_of_acyclic (Coeff X) _ U
    (fun i ↦ OpenRestriction.smooth_acyclic U 𝓘(ℝ,E) (Coeff X) (D.w i).smoothSheaf
      (localToSmooth 𝓘(ℝ,E) X ⊤))

def dOpen (U : Opens X) (n : ℕ) := (D.d n).component U

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X] [T2Space X] [SigmaCompactSpace X] in
theorem squareOpen (U : Opens X) (n : ℕ) (s : (D.P n).obj U) :
    D.dOpen U (n+1) (D.dOpen U n s) = 0 := D.square n U s

abbrev OpenCohomology (U : Opens X) (q : ℕ) :=
  NonnegativeCohomology.Cohomology (D.dOpen U) (D.squareOpen U) q

abbrev OpenCycles (U : Opens X) (q : ℕ) :=
  NonnegativeCohomology.cycles (D.dOpen U) q

def openClass (U : Opens X) (q : ℕ) :
    D.OpenCycles U q →ₗ[ℂ] D.OpenCohomology U q :=
  NonnegativeCohomology.classOf _ (D.squareOpen U) q

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X] [T2Space X] [SigmaCompactSpace X] in
theorem openClass_surjective (U : Opens X) (q : ℕ) :
    Function.Surjective (D.openClass U q) :=
  (NonnegativeCohomology.boundaries _ (D.squareOpen U) q).mkQ_surjective

def openEquiv (U : Opens X) (n : ℕ) :
    (toComplex X).obj ((evaluate (Coeff X) U).obj (D.w n).term) ≃ₗ[ℂ] (D.P n).obj U where
  toFun s := s
  invFun s := s
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' z s := (D.w n).scale_const U
    ((localToSmooth 𝓘(ℝ,E) X ⊤).hom.app (op U)
      ((Coeff X).obj.map (homOfLE (le_top : U ≤ ⊤)).op (scalars X z))) z (fun _ ↦ rfl) s

def openModel (U : Opens X) : D.Model (evaluate (Coeff X) U) (D.dOpen U) where
  e n := D.openEquiv U n
  comm _ _ := rfl

abbrev OpenH (U : Opens X) (q : ℕ) :=
  intrinsic (Coeff X) U q ⋙ toComplex X

include k in
def localCompare (U : Opens X) (q : ℕ) :
    (OpenH U q).obj F ≃ₗ[ℂ] D.OpenCohomology U q :=
  ((toComplex X).mapIso (localModel (Coeff X) (D.fine_res k) U (D.computes k U) q)).toLinearEquiv.trans
    ((D.openModel U).homology (D.squareOpen U) q)

end ANNS.ChapterII.LocalDeRham.Diagram
