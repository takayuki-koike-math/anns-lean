module

public import ANNS.ChapterIII.CechGlobalDescent

/-! # ANNS III.2.161, (218). Zeroth degree of the signed comparison -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.DolbeaultRows
open ANNS ANNS.ChapterII ANNS.ChapterII.LocalDeRham

open FunctionRegularity SheafModules
open scoped ContDiff Manifold
variable {X : TopCat.{0}} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E X] {U V W : Opens X} {P Q : LinearOpenPresheaf.{0,0} X}
variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X] [T2Space X] [SigmaCompactSpace X]


open OrderedCech OrderedCech.Comparison
attribute [local instance] ANNS.ChapterII.sections_additive OrderedCech.has_ext
open SheafModules.CompactMV.Intrinsic (onOpen)
variable (D : Diagram E X) {ι : Type} {O : ι → Opens X}

open HomologicalComplex ResolutionCycles ResolutionSign
variable {N : SheafOfModules.{0} (Coeff X)} {a : N ⟶ D.K.X 0}
    (h : LocalResolution (Coeff X) (localToSmooth 𝓘(ℝ,E) X ⊤) D.K a)

theorem ordinary_zero (hu : iSup O = ⊤) (s : (Γ X).obj N)
    (x : NonnegativeCohomology.cycles D.δ 0) (hx : (Γ X).map a s = x.val) :
    D.ordinary h 0 (CechSign.via hu N 0
      (cl (CechSign.aug N O s) (augmentation_closed _ _ _))) =
      NonnegativeCohomology.classOf _ D.sq 0 x := by
  rw [CechSign.via_zero]
  let k := smooth_term_acyclic 𝓘(ℝ,E) X ⊤ h
  let z := (Γ X).map (k.augmentation (Γ X)).hom s
  have hz : D.globalValue 0 z = x.val := by
    refine Eq.trans ?_ hx
    change (Γ X).map (D.K.iCycles 0) ((Γ X).map _ s) = _
    rw [← ConcreteCategory.comp_apply,← CategoryTheory.Functor.map_comp,augmentation_i]
  have e : (canonical (Γ X) k 0).hom ((Γ X).toRightDerivedZero.app N s) =
      CechSign.globalClass D.K 0 z := ConcreteCategory.congr_hom (zero_compare (Γ X) k) s
  exact (congrArg (D.globalModel.homology D.sq 0) e).trans (D.globalClass 0 z x hz)

end ANNS.ChapterIII.DolbeaultRows
