module

public import ANNS.ChapterII.DerivedSquareRealize

/-! # ANNS II.3.49, II.3.69. Invariance of a concrete realization under a cochain isomorphism. -/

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

def change (u : V ≅ W') : applied Q W' ≅ applied F K :=
  (Q.mapHomologicalComplex _).mapIso u.symm ≪≫ i

theorem realize_change (u : V ≅ W') (q : ℕ) :
    (realize h Q (change Q i u) q).hom =
      (realize h Q i q).hom ≫ Q.map (homologyMap u.hom q) := by
  have hn : homologyMap (appliedMap Q u.hom) q ≫ (classIso Q W' q).hom =
      (classIso Q V q).hom ≫ Q.map (homologyMap u.hom q) :=
    ShortComplex.mapHomologyIso_hom_naturality ((shortComplexFunctor _ _ q).map u.hom) Q
  simp only [realize,change,Iso.trans_hom,homologyMapIso_hom,Iso.symm_hom,
    Iso.trans_inv,CategoryTheory.Functor.mapIso_inv,Iso.symm_inv,
    homologyMap_comp,Category.assoc,← hn]

end ANNS.ChapterII.DerivedAcross
