module

public import ANNS.ChapterII.LocalizationCriteria
public import ANNS.ChapterI.ModuleHomologyRepresentatives

/-! # ANNS II.3.71–72. Compute in an auxiliary resolution without assuming the source row exact. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.SheafModules.Localization

universe u

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
    (W : Opens X) {F : SheafOfModules.{u} R} {U V : Opens X}

open HomologicalComplex ResolutionCycles
open OpenDerived (evaluate intrinsic restrictGlobal asComplex out outGlobal global_out
  localIso coeffResolution)
open MayerVietoris (underlying)
open LocalSequence (off supportGroups)
open DerivedSquare (classIso)
attribute [local instance] ANNS.ChapterII.sections_additive lemma_3_69
open ResolutionSign
open OpenDerived (Computes localModel onMap model model_lift)
open CompactMV (lift lift_exists)
open CompactMV.Intrinsic.Elements (classOf)

variable {K L : CochainComplex (SheafOfModules.{u} R) ℕ} {a : F ⟶ K.X 0}
    (k : CompactMV.FineResolution R a) (hw : Computes R k W)

def rowMap (φ : K ⟶ L) : row R W K ⟶ row R W L where
  τ₁ := appliedMap (gamma R (off W)) φ
  τ₂ := appliedMap (Γ R) φ
  τ₃ := onMap R φ W
  comm₁₂ := ((discardSupport R (off W)).mapHomologicalComplex _).naturality φ
  comm₂₃ := ((restrictSections R W).mapHomologicalComplex _).naturality φ

/-- A single lift suffices, even if most sections in the source row do not extend. -/
theorem δ_on_class {Λ : Type u} [Ring Λ]
    {P Q : ShortComplex (CochainComplex (ModuleCat.{u} Λ) ℕ)}
    (φ : P ⟶ Q) (h : Q.ShortExact) (q : ℕ)
    (c : P.X₃.X q) (hc : P.X₃.d q (q+1) c = 0)
    (b : P.X₂.X q) (hb : P.g.f q b = c)
    (z : P.X₁.X (q+1)) (hz : P.X₁.d (q+1) (q+2) z = 0)
    (hd : P.f.f (q+1) z = P.X₂.d q (q+1) b) :
    h.δ q (q+1) rfl (homologyMap φ.τ₃ q (classOf _ q c hc)) =
      homologyMap φ.τ₁ (q+1) (classOf _ (q+1) z hz) := by
  have hc' : Q.X₃.d q (q+1) (φ.τ₃.f q c) = 0 := by
    rw [← ConcreteCategory.comp_apply,φ.τ₃.comm,ConcreteCategory.comp_apply,hc,map_zero]
  have hz' : Q.X₁.d (q+1) (q+2) (φ.τ₁.f (q+1) z) = 0 := by
    rw [← ConcreteCategory.comp_apply,φ.τ₁.comm,ConcreteCategory.comp_apply,hz,map_zero]
  have hb' : Q.g.f q (φ.τ₂.f q b) = φ.τ₃.f q c :=
    (ConcreteCategory.congr_hom (congrArg (fun m : P.X₂ ⟶ Q.X₃ ↦ m.f q) φ.comm₂₃) b).trans
      (congrArg (φ.τ₃.f q) hb)
  have hd' : Q.f.f (q+1) (φ.τ₁.f (q+1) z) = Q.X₂.d q (q+1) (φ.τ₂.f q b) :=
    (ConcreteCategory.congr_hom (congrArg (fun m : P.X₁ ⟶ Q.X₂ ↦ m.f (q+1)) φ.comm₁₂) z).trans
      ((congrArg (φ.τ₂.f (q+1)) hd).trans (ConcreteCategory.congr_hom (φ.τ₂.comm q (q+1)).symm b))
  have h₁ : homologyMap φ.τ₃ q (classOf _ q c hc) = classOf _ q _ hc' := by
    unfold classOf
    apply ModuleHomologyRepresentatives.homologyMap_cyclesMk
    rfl
  have h₂ : homologyMap φ.τ₁ (q+1) (classOf _ (q+1) z hz) = classOf _ (q+1) _ hz' := by
    unfold classOf
    apply ModuleHomologyRepresentatives.homologyMap_cyclesMk
    rfl
  rw [h₁,h₂]
  exact h.δ_apply q (q+1) rfl _ hc' _ hb' _ hd' (q+2) (by simp)

end ANNS.ChapterII.SheafModules.Localization
