module

public import ANNS.ChapterII.LocalDRClass

/-! # ANNS II.3.65, II.3.73. Global representatives and the equations of A.1.5. -/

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
attribute [local instance] ANNS.ChapterII.sections_additive OrderedCech.has_ext
open HomologicalComplex ResolutionCycles
variable (D : Diagram E X) {N : SheafOfModules.{0} (Coeff X)}
    {a : N ⟶ D.K.X 0} (h : LocalResolution (Coeff X) (localToSmooth 𝓘(ℝ,E) X ⊤) D.K a)
    {ι : Type} {O : ι → Opens X} (hu : iSup O = ⊤)


def globalValue (q : ℕ) (s : (Γ X).obj (D.K.cycles q)) : (D.P q).obj ⊤ :=
  (Γ X).map (D.K.iCycles q) s

theorem exists_cycle (q : ℕ) (x : NonnegativeCohomology.cycles D.δ q) :
    ∃ s, D.globalValue q s = x.val := by
  let L := D.sections (Γ X)
  let y : L.X q := (D.globalModel.e q).symm x.val
  have hy : L.d q (q+1) y = 0 := by
    change (Γ X).map (D.K.d q (q+1)) y = 0
    rw [D.K_d]
    exact x.property
  let z := L.cyclesMk y (q+1) (by simp) hy
  refine ⟨(cyclesComparison (Γ X) D.K q).inv z, ?_⟩
  have e : (cyclesComparison (Γ X) D.K q).inv ≫ (Γ X).map (D.K.iCycles q) =
      L.iCycles q := by
    rw [← cyclesComparison_i, Iso.inv_hom_id_assoc]
  exact (ConcreteCategory.congr_hom e z).trans (L.i_cyclesMk _ _ _ _)

theorem globalClass (q : ℕ) (s : (Γ X).obj (D.K.cycles q))
    (x : NonnegativeCohomology.cycles D.δ q) (hx : D.globalValue q s = x.val) :
    D.globalModel.homology D.sq q (CechSign.globalClass D.K q s) =
      NonnegativeCohomology.classOf _ D.sq q x := by
  refine D.globalModel.homology_class D.sq q ((cyclesComparison (Γ X) D.K q).hom s) x ?_
  exact (congrArg (D.globalModel.e q) (ConcreteCategory.congr_hom
    (cyclesComparison_i (Γ X) D.K q) s)).trans hx

open OrderedCech.Comparison

theorem ordinary_steps {n : ℕ} (z : CechSign.C N O (n+1))
    (hz : OrderedCech.Comparison.d (CechSign.ab N) O (n+1) z = 0)
    (s : (Γ X).obj (D.K.cycles (n+1))) (x : NonnegativeCohomology.cycles D.δ (n+1))
    (hx : D.globalValue (n+1) s = x.val)
    (st : CechSign.Steps D.K O 0 n (CechSign.push O a (n+1) z) n s) :
    D.ordinary h (n+1) (CechSign.via hu N (n+1) (cl z hz)) =
      ResolutionSign.sign (n+1) • NonnegativeCohomology.classOf _ D.sq (n+1) x := by
  have he := CechSign.remark_A_1_5 hu (smooth_term_acyclic 𝓘(ℝ,E) X ⊤ h) z hz s st
  let f := D.globalModel.homology D.sq (n+1)
  have e : ∀ y : (D.sections (Γ X)).homology (n+1),
      f (ResolutionSign.sign (n+1) • y) = ResolutionSign.sign (n+1) • f y :=
    fun y ↦ map_zsmul f _ y
  exact (congrArg f he).trans ((e _).trans
    (congrArg (ResolutionSign.sign (n+1) • ·) (D.globalClass _ s x hx)))

end Diagram

end ANNS.ChapterII.LocalDeRham
