module

public import ANNS.ChapterIII.CechResolutionZero

/-! # ANNS III.2.161, (218). Underlying global cycles and the zeroth edge -/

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

theorem global_closed (m : ℕ) (s : (Γ X).obj (D.K.cycles m)) :
    D.δ m (D.globalValue m s) = 0 := by
  have e : (Γ X).map (D.K.iCycles m) ≫
      (Γ X).map (D.K.d m (m+1)) = 0 := by
    rw [← CategoryTheory.Functor.map_comp,D.K.iCycles_d,CategoryTheory.Functor.map_zero]
  rw [Diagram.K_d] at e
  exact ConcreteCategory.congr_hom e s

include h in
theorem aug_closed (s : (Γ X).obj N) : D.δ 0 ((Γ X).map a s) = 0 := by
  have e : (Γ X).map a ≫ (Γ X).map (D.K.d 0 1) = 0 := by
    rw [← CategoryTheory.Functor.map_comp,h.augmentation,CategoryTheory.Functor.map_zero]
  rw [Diagram.K_d] at e
  exact ConcreteCategory.congr_hom e s

include h in
theorem ordinary_aug (hu : iSup O = ⊤) (z : CechSign.C N O 0)
    (hz : d (CechSign.ab N) O 0 z = 0)
    (x : NonnegativeCohomology.cycles D.δ 0)
    (hx : CechSign.push O a 0 z = CechSign.aug (D.K.X 0) O x.val) :
    D.ordinary h 0 (CechSign.via hu N 0 (cl z hz)) =
      NonnegativeCohomology.classOf _ D.sq 0 x := by
  obtain ⟨s,hs⟩ := (gluing _ O hu z hz).exists
  change CechSign.aug N O s = z at hs
  subst z
  rw [CechSign.push_aug] at hx
  exact ordinary_zero D h hu s x ((gluing _ O hu _ (augmentation_closed _ _ _)).unique hx rfl)

end ANNS.ChapterIII.DolbeaultRows
