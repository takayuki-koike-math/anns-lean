module

public import ANNS.ChapterII.FamilyMVCompare
public import ANNS.ChapterII.SupportChangeClass

/-! # ANNS II.3.73–74. Identification of classes on the relative support complex with actual derived classes. -/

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

open CompactMV
attribute [local instance] ANNS.ChapterII.sections_additive lemma_3_69
variable (D : Diagram E X) {F : SheafOfModules.{0} (Coeff X)} {a : F ⟶ D.K.X 0}
    (k : LocalResolution (Coeff X) (localToSmooth 𝓘(ℝ,E) X ⊤) D.K a)



abbrev relCycles (U : Opens X) (q : ℕ) := NonnegativeCohomology.cycles (D.δs (withinOpen U)) q

def relClass (U : Opens X) (q : ℕ) : D.relCycles U q →ₗ[ℂ] D.On U q :=
  NonnegativeCohomology.classOf _ (D.sqs (withinOpen U)) q

theorem relClass_surjective (U : Opens X) (q : ℕ) : Function.Surjective (D.relClass U q) :=
  (NonnegativeCohomology.boundaries _ (D.sqs (withinOpen U)) q).mkQ_surjective

abbrev relComplex (U : Opens X) :=
  D.sections (gamma (Coeff X) (withinOpen U))

theorem rel_d (U : Opens X) (q : ℕ) (x : D.Term (withinOpen U) q) :
    (D.relComplex U).d q (q+1) x = D.δs (withinOpen U) q x := by
  change (gamma (Coeff X) _).map (D.K.d q (q+1)) x = _
  rw [D.K_d]
  rfl

theorem rel_closed (U : Opens X) (q : ℕ) (x : D.relCycles U q) :
    (D.relComplex U).d q (q+1) x.val = 0 := (D.rel_d U q x.val).trans x.property

def relLift (U : Opens X) (q : ℕ) (x : D.relCycles U q) : (D.relComplex U).cycles q :=
  (D.relComplex U).cyclesMk (i := q) x.val (q+1) (by simp) (D.rel_closed U q x)

theorem relLift_val (U : Opens X) (q : ℕ) (x : D.relCycles U q) :
    (D.relComplex U).iCycles q (D.relLift U q x) = x.val :=
  (D.relComplex U).i_cyclesMk _ _ _ _

def fineClass (U : Opens X) (q : ℕ) (x : D.relCycles U q) : CompactMV.H (Coeff X) D.K U q :=
  MayerVietoris.cocycleClass _ q x.val (D.rel_closed U q x)

variable [LocallyCompactSpace X]

theorem relative_class (U : Opens X) (q : ℕ) (x : D.relCycles U q) :
    D.relativeAdd k U q ((fineIso (Coeff X) (D.fine_res k) U q).hom (D.fineClass U q x)) =
      D.relClass U q x := by
  let T := gamma (Coeff X) (withinOpen U)
  let h := smooth_supported (withinOpen U) (enlarges U) (D := D) k
  let L := D.relComplex U
  let y := L.homologyπ q (D.relLift U q x)
  let z := (ResolutionSign.canonical T h q).inv y
  have e : (canonicalOn (Coeff X) (D.fine_res k) U q).hom z = D.fineClass U q x := by
    change ((L.sc q).mapHomologyIso (RelativeClass.U (RingOf X))).inv
      ((ResolutionSign.canonical T h q).hom ((ResolutionSign.canonical T h q).inv y)) = _
    rw [← ConcreteCategory.comp_apply,Iso.inv_hom_id]
    exact RelativeClass.cocycleClass L q (D.relLift U q x) x.val (D.rel_closed U q x)
      (D.relLift_val U q x)
  rw [← e,← AddCommGrpCat.comp_apply,canonicalOn_fine]
  change (D.supportModel (withinOpen U)).homology (D.sqs (withinOpen U)) q
    ((ResolutionSign.canonical T h q).hom ((ResolutionSign.canonical T h q).inv y)) = _
  rw [← ConcreteCategory.comp_apply,Iso.inv_hom_id]
  exact (D.supportModel (withinOpen U)).homology_class (D.sqs (withinOpen U)) q
    (D.relLift U q x) x (D.relLift_val U q x)

end ANNS.ChapterII.LocalDeRham.Diagram
