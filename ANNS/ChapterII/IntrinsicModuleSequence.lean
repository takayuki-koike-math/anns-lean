module

public import ANNS.ChapterII.IntrinsicModuleBoundary

/-! # ANNS II.3.74. The intrinsic long exact sequence in modules over Γ(X,R). -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.SheafModules.CompactMV.Intrinsic

universe u

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
    (W : Opens X)

open MayerVietoris (res underlying)
open HomologicalComplex
variable [T2Space X]

variable (F : SheafOfModules.{u} R) {U V T : Opens X}

def moduleDiagonal (U V : Opens X) (q : ℕ) :
    (localModules R (U ⊓ V) q).obj F ⟶
      (localModules R U q).obj F ⊞ (localModules R V q).obj F :=
  biprod.lift ((extension R inf_le_left q).app F) ((extension R inf_le_right q).app F)

def moduleSubtract (U V : Opens X) (q : ℕ) :
    (localModules R U q).obj F ⊞ (localModules R V q).obj F ⟶ (compactCohomology R q).obj F :=
  biprod.desc ((extensionTop R U q).app F) (-((extensionTop R V q).app F))

attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryProducts

def modulePair (U V : Opens X) (q : ℕ) :=
  (underlying R ⊤).mapBiprod ((localModules R U q).obj F) ((localModules R V q).obj F)

theorem diagonal_linear (U V : Opens X) (q : ℕ) :
    (underlying R ⊤).map (moduleDiagonal R F U V q) ≫ (modulePair R F U V q).hom =
      diagonal R F U V q := by
  rw [diagonal,extend_eq,extend_eq]
  exact biprod.map_lift_mapBiprod (underlying R ⊤) _ _ _ _

theorem subtract_linear (U V : Opens X) (q : ℕ) :
    (underlying R ⊤).map (moduleSubtract R F U V q) =
      (modulePair R F U V q).hom ≫ subtract R F U V q := by
  rw [subtract,toAmbient_eq,toAmbient_eq,← CategoryTheory.Functor.map_neg]
  exact (biprod.mapBiprod_hom_desc (underlying R ⊤) _ _ _ _).symm

omit [T2Space X] in
theorem reflect_exact {A B C : ModuleCat.{u} (R.obj.obj (op ⊤))}
    {a : A ⟶ B} {b : B ⟶ C}
    (e : ExactPair ((underlying R ⊤).map a) ((underlying R ⊤).map b)) :
    ExactPair a b := by
  obtain ⟨w,hw⟩ := e
  have hz : a ≫ b = 0 := by
    apply (underlying R ⊤).map_injective
    rw [CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_zero,w]
  exact ⟨hz,((ShortComplex.mk a b hz).exact_map_iff_of_faithful _).mp hw⟩

variable [LocallyCompactSpace X]

theorem proposition_3_74_modules (h : U ⊔ V = ⊤) :
    Mono (moduleDiagonal R F U V 0) ∧ ∀ q : ℕ,
      ExactPair (moduleDiagonal R F U V q) (moduleSubtract R F U V q) ∧
      ExactPair (moduleSubtract R F U V q) (moduleConnecting R F h q) ∧
      ExactPair (moduleConnecting R F h q) (moduleDiagonal R F U V (q+1)) := by
  obtain ⟨hm,he⟩ := proposition_3_74 R F h
  let D := underlying R ⊤
  constructor
  · have h₀ : Mono (D.map (moduleDiagonal R F U V 0) ≫ (modulePair R F U V 0).hom) := by
      rw [diagonal_linear]
      exact hm
    have h₁ := mono_of_mono (D.map (moduleDiagonal R F U V 0)) (modulePair R F U V 0).hom
    exact (ModuleCat.mono_iff_injective _).mpr ((AddCommGrpCat.mono_iff_injective _).mp h₁)
  intro q
  have d (n : ℕ) : D.map (moduleDiagonal R F U V n) ≫ (modulePair R F U V n).hom =
      (Iso.refl _).hom ≫ diagonal R F U V n :=
    (diagonal_linear R F U V n).trans (Category.id_comp _).symm
  have s : D.map (moduleSubtract R F U V q) ≫ (Iso.refl _).hom =
      (modulePair R F U V q).hom ≫ subtract R F U V q :=
    (Category.comp_id _).trans (subtract_linear R F U V q)
  have c : D.map (moduleConnecting R F h q) ≫ (Iso.refl _).hom =
      (Iso.refl _).hom ≫ connecting R F h q :=
    (Category.comp_id _).trans ((connecting_linear R F h q).symm.trans (Category.id_comp _).symm)
  obtain ⟨ha,hb,hc⟩ := he q
  exact ⟨reflect_exact R (ha.transport (Iso.refl _) (modulePair R F U V q) (Iso.refl _) (d q) s),
    reflect_exact R (hb.transport (modulePair R F U V q) (Iso.refl _) (Iso.refl _) s c),
    reflect_exact R (hc.transport (Iso.refl _) (Iso.refl _) (modulePair R F U V (q+1)) c (d _))⟩

end ANNS.ChapterII.SheafModules.CompactMV.Intrinsic
