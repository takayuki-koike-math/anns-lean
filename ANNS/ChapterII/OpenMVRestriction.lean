module

public import ANNS.ChapterII.OpenMVClass

/-! # ANNS II.3.65–67. Compatibility with the concrete maps on the quotients of closed sections. -/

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


open HomologicalComplex

def restrictOpen (i : V ≤ U) (n : ℕ) := (D.P n).restriction V U i

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X] [T2Space X] [SigmaCompactSpace X] in
theorem restrict_d (i : V ≤ U) (n : ℕ) (s : (D.P n).obj U) :
    D.restrictOpen i (n+1) (D.dOpen U n s) = D.dOpen V n (D.restrictOpen i n s) :=
  ((D.d n).natural _ _ i s).symm

abbrev resCycle (i : V ≤ U) (q : ℕ) :=
  NonnegativeCohomology.cyclesMap (D.dOpen U) (D.dOpen V) (D.restrictOpen i) (D.restrict_d i) q

def openRestrict (i : V ≤ U) (q : ℕ) : D.OpenCohomology U q →ₗ[ℂ] D.OpenCohomology V q :=
  NonnegativeCohomology.cohomologyMap _ (D.squareOpen U) _ (D.squareOpen V)
    (D.restrictOpen i) (D.restrict_d i) q

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X] [T2Space X] [SigmaCompactSpace X] in
theorem openRestrict_class (i : V ≤ U) (q : ℕ) (x : D.OpenCycles U q) :
    D.openRestrict i q (D.openClass U q x) = D.openClass V q (D.resCycle i q x) :=
  NonnegativeCohomology.cohomologyMap_classOf _ _ _ _ _ _ _ _

theorem resMap_class (i : V ≤ U) (q : ℕ) (x : D.OpenCycles U q) :
    homologyMap (resMap (Coeff X) D.K i) q (D.sectionClass U q x) =
      D.sectionClass V q (D.resCycle i q x) := by
  unfold sectionClass classOf
  apply ModuleHomologyRepresentatives.homologyMap_cyclesMk
  rfl

theorem local_restrict_rep (i : V ≤ U) (q : ℕ) (x : D.OpenCycles U q) :
    (OpenDerived.restrict (Coeff X) i q).app F (D.localRepresentative k U q x) =
      D.localRepresentative k V q (D.resCycle i q x) := by
  let l := localModel (Coeff X) (D.fine_res k) V (D.computes k V) q
  apply (ModuleCat.mono_iff_injective l.hom).mp inferInstance
  unfold localRepresentative
  rw [← ConcreteCategory.comp_apply,OpenDerived.local_res _ _ _ (D.computes k U),
    ← ConcreteCategory.comp_apply _ (_ ≫ _),Iso.inv_hom_id_assoc]
  exact (D.resMap_class i q x).trans
    (ConcreteCategory.congr_hom l.inv_hom_id _).symm

theorem global_restrict_rep (V : Opens X) (q : ℕ) (x : D.OpenCycles ⊤ q) :
    (OpenDerived.restrictGlobal (Coeff X) V q).app F (D.globalRepresentative k q x) =
      D.localRepresentative k V q (D.resCycle le_top q x) := by
  let l := localModel (Coeff X) (D.fine_res k) V (D.computes k V) q
  apply (ModuleCat.mono_iff_injective l.hom).mp inferInstance
  unfold globalRepresentative localRepresentative
  rw [← ConcreteCategory.comp_apply,OpenDerived.whole_res _ _ _ (D.computes k ⊤),
    ← ConcreteCategory.comp_apply _ (_ ≫ _),Iso.inv_hom_id_assoc]
  exact (D.resMap_class le_top q x).trans
    (ConcreteCategory.congr_hom l.inv_hom_id _).symm

end ANNS.ChapterII.LocalDeRham.Diagram
