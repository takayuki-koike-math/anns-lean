module

public import ANNS.ChapterII.DifferenceComplex
public import ANNS.ChapterII.FlabbyAcyclic

/-! # ANNS II.3.67. Sections and the difference map on complexes of flabby modules -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace MayerVietoris
open SheafModules

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
    {U V W : Opens X} (F : SheafOfModules.{u} R)
attribute [local instance] ANNS.ChapterII.sections_additive

def sections (U : Opens X) : SheafOfModules.{u} R ⥤ AddCommGrpCat.{u} :=
  SheafOfModules.evaluation R (op U) ⋙ forget₂ _ AddCommGrpCat

instance sections_additive (U : Opens X) : (sections R U).Additive := by
  unfold sections
  infer_instance

def restriction (h : V ≤ U) : sections R U ⟶ sections R V where
  app M := M.val.presheaf.map (homOfLE h).op
  naturality := by
    intro M N f
    exact (((PresheafOfModules.toPresheaf _).map f.val).naturality (homOfLE h).op).symm

theorem restriction_comp (h : V ≤ U) (k : W ≤ V) :
    (restriction R h).app F ≫ (restriction R k).app F = (restriction R (k.trans h)).app F :=
  (F.val.presheaf.map_comp (homOfLE h).op (homOfLE k).op).symm

def row (U V : Opens X) : ShortComplex AddCommGrpCat.{u} :=
  signed ((restriction R (le_top : U ≤ ⊤)).app F) ((restriction R (le_top : V ≤ ⊤)).app F)
    ((restriction R (inf_le_left : U ⊓ V ≤ U)).app F)
    ((restriction R (inf_le_right : U ⊓ V ≤ V)).app F)
    (by rw [restriction_comp,restriction_comp])

theorem row_shortExact (h : U ⊔ V = ⊤) (hf : IsFlabby R F) : (row R F U V).ShortExact :=
  signed_shortExact _ _ _ _ _ (eq_of_pair R F h) (glue_pair R F h)
    ((isFlabby_iff_restrictions_surjective R F).mp hf U _ inf_le_left)

variable (K : CochainComplex (SheafOfModules.{u} R) ℕ)

abbrev onOpen (U : Opens X) : CochainComplex AddCommGrpCat.{u} ℕ :=
  ((sections R U).mapHomologicalComplex _).obj K

def restrictComplex (h : V ≤ U) : onOpen R K U ⟶ onOpen R K V :=
  ((restriction R h).mapHomologicalComplex _).app K

theorem restrictComplex_comp (h : V ≤ U) (k : W ≤ V) :
    restrictComplex R K h ≫ restrictComplex R K k = restrictComplex R K (k.trans h) := by
  ext n : 1
  exact restriction_comp R (K.X n) h k

def mv (U V : Opens X) : ShortComplex (CochainComplex AddCommGrpCat.{u} ℕ) :=
  signed (restrictComplex R K (le_top : U ≤ ⊤)) (restrictComplex R K (le_top : V ≤ ⊤))
    (restrictComplex R K (inf_le_left : U ⊓ V ≤ U))
    (restrictComplex R K (inf_le_right : U ⊓ V ≤ V))
    (by rw [restrictComplex_comp,restrictComplex_comp])

theorem mv_shortExact (h : U ⊔ V = ⊤) (hf : ∀ i, IsFlabby R (K.X i)) :
    (mv R K U V).ShortExact := by
  apply (HomologicalComplex.shortExact_iff_degreewise_shortExact _).mpr
  intro i
  let T := HomologicalComplex.eval AddCommGrpCat.{u} (ComplexShape.up ℕ) i
  unfold mv
  refine (ShortComplex.shortExact_iff_of_iso (signed_map T _ _ _ _ _)).mpr ?_
  exact row_shortExact R (K.X i) h (hf i)

end MayerVietoris

end ANNS.ChapterII
