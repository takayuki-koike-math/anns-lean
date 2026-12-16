module

public import ANNS.ChapterII.DerivedAcrossMap
public import ANNS.ChapterII.DerivedSquareProject

/-! # ANNS II.3.49, II.3.69. Compute pullback on concrete complexes related by an exact forgetful functor. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits

namespace ANNS.ChapterII.DerivedAcross

universe e he
universe c b d hc hb hd

open HomologicalComplex ResolutionCycles ResolutionSign
variable {C : Type c} [Category.{hc} C] [Abelian C]
    {B : Type b} [Category.{hb} B] [Abelian B]
    {D : Type d} [Category.{hd} D] [Abelian D]

variable (A : C ⥤ B) [A.Additive] [PreservesFiniteLimits A] [PreservesFiniteColimits A]
    {F : C ⥤ D} [F.Additive] {G : B ⥤ D} [G.Additive]
    (α : F ⟶ A ⋙ G) {X Y : C} {Z W : B}
    {K L : CochainComplex C ℕ} {T U : CochainComplex B ℕ}
    {a : X ⟶ K.X 0} {b : Y ⟶ L.X 0} {c : Z ⟶ T.X 0}

variable [EnoughInjectives C] [EnoughInjectives B]
    [PreservesFiniteLimits F] [PreservesFiniteLimits G]
    (h : IsAcyclicResolution F K a) (k : IsAcyclicResolution G T c)

variable {E : Type e} [Category.{he} E] [Abelian E]
    (Q : E ⥤ D) [Q.Additive] [PreservesFiniteLimits Q] [PreservesFiniteColimits Q]
    {V W' : CochainComplex E ℕ} (i : applied Q V ≅ applied F K)
    (j : applied Q W' ≅ applied G T)

open DerivedSquare (classIso)

def realize (q : ℕ) : (F.rightDerived q).obj X ≅ Q.obj (V.homology q) :=
  canonical F h q ≪≫ homologyMapIso i.symm q ≪≫ classIso Q V q

theorem realize_map (f : A.obj X ⟶ Z) (φ : applied A K ⟶ T) (p : V ⟶ W')
    (hφ : A.map a ≫ φ.f 0 = f ≫ c)
    (ep : i.hom ≫ link A α φ = appliedMap Q p ≫ j.hom) (q : ℕ) :
    map A α f q ≫ (realize k Q j q).hom =
      (realize h Q i q).hom ≫ Q.map (homologyMap p q) := by
  have ep' : link A α φ ≫ j.inv = i.inv ≫ appliedMap Q p := by
    rw [← cancel_epi i.hom,← Category.assoc,ep,Category.assoc,Iso.hom_inv_id,
      Category.comp_id,Iso.hom_inv_id_assoc]
  have hn : homologyMap (appliedMap Q p) q ≫ (classIso Q W' q).hom =
      (classIso Q V q).hom ≫ Q.map (homologyMap p q) :=
    ShortComplex.mapHomologyIso_hom_naturality ((shortComplexFunctor _ _ q).map p) Q
  simp only [realize,Iso.trans_hom,homologyMapIso_hom,Iso.symm_hom,Category.assoc]
  rw [← Category.assoc,map,Category.assoc ((derived A α q).app X),canonical_map A α h k f φ hφ,
    Category.assoc,← Category.assoc (homologyMap (link A α φ) q),← homologyMap_comp,
    ep',homologyMap_comp,Category.assoc,hn]

end ANNS.ChapterII.DerivedAcross
