module

public import ANNS.ChapterII.DerivedSquareComplex

/-! # ANNS II.3.49, II.3.74. Map classes and cycles through an exact functor. -/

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

variable (P : E ⥤ D) [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
    (K : CochainComplex E ℕ)

abbrev cycleIso (i : ℕ) : (applied P K).cycles i ≅ P.obj (K.cycles i) :=
  (K.sc i).mapCyclesIso P

abbrev classIso (i : ℕ) : (applied P K).homology i ≅ P.obj (K.homology i) :=
  (K.sc i).mapHomologyIso P

theorem cycles_i (i : ℕ) :
    (cycleIso P K i).hom ≫ P.map (K.iCycles i) = (applied P K).iCycles i :=
  (K.sc i).mapCyclesIso_hom_iCycles P

theorem cycles_inv (i : ℕ) :
    (cycleIso P K i).inv ≫ (applied P K).iCycles i = P.map (K.iCycles i) := by
  rw [← cycles_i,Iso.inv_hom_id_assoc]

theorem maps_π (S : ShortComplex E) :
    (S.map P).homologyπ ≫ (S.mapHomologyIso P).hom =
      (S.mapCyclesIso P).hom ≫ P.map S.homologyπ := by
  let h := S.homologyData.left
  rw [h.mapHomologyIso_eq P,h.mapCyclesIso_eq P]
  simp only [Iso.trans_hom,CategoryTheory.Functor.mapIso_hom,Iso.symm_hom]
  rw [← Category.assoc,ShortComplex.LeftHomologyData.homologyπ_comp_homologyIso_hom,
    Category.assoc,Category.assoc,← P.map_comp,← h.π_comp_homologyIso_inv]
  exact congrArg (fun m ↦ (h.map P).cyclesIso.hom ≫ m) (P.map_comp _ _).symm

theorem cycles_π (i : ℕ) :
    (applied P K).homologyπ i ≫ (classIso P K i).hom =
      (cycleIso P K i).hom ≫ P.map (K.homologyπ i) := by
  exact maps_π P (K.sc i)

theorem lift_class {Z : E} (i : ℕ) (f : Z ⟶ K.X i) (hf : f ≫ K.d i (i+1) = 0)
    (h : P.map f ≫ (applied P K).d i (i+1) = 0) :
    (applied P K).liftCycles (P.map f) (i+1) (by simp) h ≫
        (applied P K).homologyπ i ≫ (classIso P K i).hom =
      P.map (K.liftCycles f (i+1) (by simp) hf ≫ K.homologyπ i) := by
  rw [cycles_π,← Category.assoc,P.map_comp]
  congr 1
  rw [← cancel_mono (P.map (K.iCycles i)),Category.assoc,cycles_i,liftCycles_i,
    ← P.map_comp,liftCycles_i]

theorem class_map (i : ℕ) {Z : E} (f : Z ⟶ K.cycles i) :
    P.map f ≫ (cycleIso P K i).inv ≫ (applied P K).homologyπ i ≫ (classIso P K i).hom =
      P.map (f ≫ K.homologyπ i) := by
  rw [cycles_π,Iso.inv_hom_id_assoc,P.map_comp]

end ANNS.ChapterII.DerivedSquare
