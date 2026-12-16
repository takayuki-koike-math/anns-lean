module

public import ANNS.ChapterII.DerivedSquareComplex

/-! # ANNS II.3.49, II.3.74. Compute the derived square on any simultaneous acyclic resolution. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits

namespace ANNS.ChapterII.DerivedSquare

universe c b d e hc hb hd he

open HomologicalComplex ResolutionCycles ResolutionSign
variable {C : Type c} [Category.{hc} C] [Abelian C]
    {B : Type b} [Category.{hb} B] [Abelian B]
    {D : Type d} [Category.{hd} D] [Abelian D]
    {E : Type e} [Category.{he} E] [Abelian E]
variable (A : C ⥤ B) [A.Additive]
    (P : E ⥤ D) [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
    {F : C ⥤ D} [F.Additive] {G : B ⥤ E} [G.Additive]
    (α : F ≅ A ⋙ G ⋙ P) {K L : CochainComplex C ℕ}

variable [EnoughInjectives C] [EnoughInjectives B]
    [PreservesFiniteLimits F] [PreservesFiniteLimits G]
    {X Y : C} {a : X ⟶ K.X 0} {b : Y ⟶ L.X 0}
    (h : IsAcyclicResolution F K a) (k : IsAcyclicResolution F L b)
    (h' : IsAcyclicResolution G (applied A K) (A.map a))
    (k' : IsAcyclicResolution G (applied A L) (A.map b))

/-- The restriction of an acyclic resolution only has to be acyclic
for the other functor. It need not be an injective resolution. -/
def comparison (h : IsAcyclicResolution F K a)
    (h' : IsAcyclicResolution G (applied A K) (A.map a)) (q : ℕ) :
    (F.rightDerived q).obj X ≅ P.obj ((G.rightDerived q).obj (A.obj X)) :=
  canonical F h q ≪≫ transport A P α K q ≪≫ P.mapIso (canonical G h' q).symm

theorem comparison_eq (q : ℕ) :
    (comparison A P α h h' q).hom ≫ P.map (canonical G h' q).hom =
      (canonical F h q).hom ≫ (transport A P α K q).hom := by
  simp only [comparison,Iso.trans_hom,CategoryTheory.Functor.mapIso_hom,Iso.symm_hom,
    Category.assoc,← CategoryTheory.Functor.map_comp,Iso.inv_hom_id,
    CategoryTheory.Functor.map_id,Category.comp_id]

theorem comparison_natural (f : X ⟶ Y) (φ : K ⟶ L) (hφ : a ≫ φ.f 0 = f ≫ b) (q : ℕ) :
    (F.rightDerived q).map f ≫ (comparison A P α k k' q).hom =
      (comparison A P α h h' q).hom ≫ P.map ((G.rightDerived q).map (A.map f)) := by
  have ha : A.map a ≫ (appliedMap A φ).f 0 = A.map f ≫ A.map b := by
    change A.map a ≫ A.map (φ.f 0) = _
    rw [← A.map_comp,hφ,A.map_comp]
  rw [← cancel_mono (P.map (canonical G k' q).hom),Category.assoc,comparison_eq,
    Category.assoc,← P.map_comp,canonical_naturality G h' k' _ _ ha,P.map_comp,
    ← Category.assoc ((comparison A P α h h' q).hom),comparison_eq,Category.assoc,
    ← transport_natural,← Category.assoc,canonical_naturality F h k φ f hφ,Category.assoc]

end ANNS.ChapterII.DerivedSquare
