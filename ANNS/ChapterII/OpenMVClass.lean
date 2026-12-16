module

public import ANNS.ChapterII.OpenMVModel

/-! # ANNS II.3.65–67. Comparison on classes of actual local sections, including the global identification. -/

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


abbrev openComplex (U : Opens X) := asComplex (Coeff X) U D.K

theorem open_d (U : Opens X) (q : ℕ) (x : (D.P q).obj U) :
    (D.openComplex U).d q (q+1) x = D.dOpen U q x := by
  change (evaluate (Coeff X) U).map (D.K.d q (q+1)) x = _
  rw [D.K_d]
  rfl

theorem open_closed (U : Opens X) (q : ℕ) (x : D.OpenCycles U q) :
    (D.openComplex U).d q (q+1) x.val = 0 := (D.open_d U q x.val).trans x.property

def sectionClass (U : Opens X) (q : ℕ) (x : D.OpenCycles U q) :
    (D.openComplex U).homology q :=
  classOf _ q x.val (D.open_closed U q x)

include k in
def localRepresentative (U : Opens X) (q : ℕ) (x : D.OpenCycles U q) :
    (OpenH U q).obj F :=
  (localModel (Coeff X) (D.fine_res k) U (D.computes k U) q).inv (D.sectionClass U q x)

include k in
def globalRepresentative (q : ℕ) (x : D.OpenCycles ⊤ q) : (H X q).obj F :=
  (wholeModel (Coeff X) (D.fine_res k) (D.computes k ⊤) q).inv (D.sectionClass ⊤ q x)

theorem local_class (U : Opens X) (q : ℕ) (x : D.OpenCycles U q) :
    D.localCompare k U q (D.localRepresentative k U q x) = D.openClass U q x := by
  let e := localModel (Coeff X) (D.fine_res k) U (D.computes k U) q
  change (D.openModel U).homology (D.squareOpen U) q (e.hom (e.inv (D.sectionClass U q x))) = _
  rw [← ConcreteCategory.comp_apply,Iso.inv_hom_id]
  let Z := D.openComplex U
  exact (D.openModel U).homology_class (D.squareOpen U) q
    (Z.cyclesMk (i := q) x.val (q+1) (by simp) (D.open_closed U q x)) x
    (Z.i_cyclesMk _ _ _ _)

theorem global_class (q : ℕ) (x : D.OpenCycles ⊤ q) :
    D.ordinary k q (D.globalRepresentative k q x) = D.openClass ⊤ q x := by
  let h := smooth_term_acyclic 𝓘(ℝ,E) X ⊤ k
  let Z := D.sections (Γ X)
  have hx : Z.d q (q+1) x.val = 0 := D.open_closed ⊤ q x
  change D.globalModel.homology D.sq q ((ResolutionSign.canonical (Γ X) h q).hom
    ((wholeModel (Coeff X) (D.fine_res k) (D.computes k ⊤) q).inv
      (classOf _ q x.val (D.open_closed ⊤ q x)))) = _
  rw [OpenDerived.whole_class]
  exact D.globalModel.homology_class D.sq q
    (Z.cyclesMk (i := q) x.val (q+1) (by simp) hx) x (Z.i_cyclesMk _ _ _ _)

end ANNS.ChapterII.LocalDeRham.Diagram
