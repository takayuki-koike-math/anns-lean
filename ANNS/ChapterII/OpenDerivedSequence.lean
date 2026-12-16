module

public import ANNS.ChapterII.OpenDerivedPair

/-! # ANNS II.3.61, II.3.67. Intrinsic Mayer–Vietoris sequence in modules over Γ(X,R). -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.SheafModules.OpenDerived

universe u

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
    (W : Opens X)

open CompactMV.Intrinsic (onOpen onRing ambient_top ambient onOpen_flabby)
open MayerVietoris (underlying res)
open HomologicalComplex ResolutionCycles ResolutionSign
attribute [local instance] ANNS.ChapterII.sections_additive
variable (F : SheafOfModules.{u} R) {U V T : Opens X}

variable (F : SheafOfModules.{u} R) {U V T : Opens X}

open MayerVietoris (left right)
open CompactMV.Intrinsic (reflect_exact)
attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryProducts

theorem proposition_3_67_modules (h : U ⊔ V = ⊤) :
    Mono (moduleDiagonal R F U V 0) ∧ ∀ q : ℕ,
      ExactPair (moduleDiagonal R F U V q) (moduleSubtract R F U V q) ∧
      ExactPair (moduleSubtract R F U V q) (connecting R F h q) ∧
      ExactPair (connecting R F h q) (moduleDiagonal R F U V (q+1)) := by
  obtain ⟨hm,he⟩ := MayerVietoris.proposition_3_67 R F h
  let D := underlying R ⊤
  constructor
  · have h₀ : Mono (D.map (moduleDiagonal R F U V 0) ≫ (modulePair R F U V 0).hom) := by
      rw [diagonal_out]
      infer_instance
    have h₁ := mono_of_mono (D.map (moduleDiagonal R F U V 0)) (modulePair R F U V 0).hom
    exact (ModuleCat.mono_iff_injective _).mpr ((AddCommGrpCat.mono_iff_injective _).mp h₁)
  intro q
  obtain ⟨ha,hb,hc⟩ := he q
  exact ⟨reflect_exact R (ha.transport ((outGlobal R q).app F) (modulePair R F U V q)
      ((out R (U ⊓ V) q).app F) (diagonal_out R F U V q) (subtract_out R F U V q)),
    reflect_exact R (hb.transport (modulePair R F U V q) ((out R (U ⊓ V) q).app F)
      ((outGlobal R (q+1)).app F) (subtract_out R F U V q) (connecting_out R F h q)),
    reflect_exact R (hc.transport ((out R (U ⊓ V) q).app F) ((outGlobal R (q+1)).app F)
      (modulePair R F U V (q+1)) (connecting_out R F h q) (diagonal_out R F U V (q+1)))⟩

theorem diagonal_natural {F G : SheafOfModules.{u} R} (f : F ⟶ G) (U V : Opens X) (q : ℕ) :
    moduleDiagonal R F U V q ≫ biprod.map ((intrinsic R U q).map f) ((intrinsic R V q).map f) =
      (sheafCohomology X R ⊤ q).map f ≫ moduleDiagonal R G U V q := by
  apply biprod.hom_ext <;> simp [moduleDiagonal]

theorem subtract_natural {F G : SheafOfModules.{u} R} (f : F ⟶ G) (U V : Opens X) (q : ℕ) :
    moduleSubtract R F U V q ≫ (intrinsic R (U ⊓ V) q).map f =
      biprod.map ((intrinsic R U q).map f) ((intrinsic R V q).map f) ≫ moduleSubtract R G U V q := by
  apply biprod.hom_ext' <;> simp [moduleSubtract]
  · exact ((restrict R inf_le_left q).naturality f).symm
  · exact ((restrict R inf_le_right q).naturality f).symm

end ANNS.ChapterII.SheafModules.OpenDerived
