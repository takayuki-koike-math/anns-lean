module

public import ANNS.ChapterII.DerivedSquareAfter

/-! # ANNS II.3.49, II.3.74. Coherence of the exact-functor comparison under composition. -/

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

variable (P : C ⥤ B) [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
    (Q : B ⥤ D) [Q.Additive] [PreservesFiniteLimits Q] [PreservesFiniteColimits Q]
    (K : CochainComplex C ℕ)

theorem cycles_comp (q : ℕ) :
    (cycleIso (P ⋙ Q) K q).hom =
      (cycleIso Q (applied P K) q).hom ≫ Q.map (cycleIso P K q).hom := by
  rw [← cancel_mono ((P ⋙ Q).map (K.iCycles q)),cycles_i]
  change _ = (_ ≫ Q.map _) ≫ Q.map (P.map (K.iCycles q))
  rw [Category.assoc,← Q.map_comp,cycles_i,cycles_i]
  rfl

theorem class_comp (q : ℕ) :
    (classIso (P ⋙ Q) K q).hom =
      (classIso Q (applied P K) q).hom ≫ Q.map (classIso P K q).hom := by
  rw [← cancel_epi ((applied (P ⋙ Q) K).homologyπ q),cycles_π,cycles_comp]
  change (_ ≫ Q.map _) ≫ Q.map (P.map (K.homologyπ q)) =
    (applied Q (applied P K)).homologyπ q ≫ _
  rw [Category.assoc,← Q.map_comp,← cycles_π,Q.map_comp,← Category.assoc,
    ← cycles_π,Category.assoc]

theorem class_comp_inv (q : ℕ) :
    (classIso (P ⋙ Q) K q).inv =
      Q.map (classIso P K q).inv ≫ (classIso Q (applied P K) q).inv := by
  rw [← cancel_mono (classIso (P ⋙ Q) K q).hom,Iso.inv_hom_id,class_comp]
  erw [Category.assoc,Iso.inv_hom_id_assoc,← Q.map_comp,Iso.inv_hom_id,Q.map_id]
  rfl

end ANNS.ChapterII.DerivedSquare
