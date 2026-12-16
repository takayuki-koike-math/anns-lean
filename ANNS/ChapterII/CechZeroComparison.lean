module

public import ANNS.ChapterII.CechZeroRefinement
public import ANNS.ChapterII.CechLeray

/-! # ANNS II.3.79. The comparison with sheaf cohomology in degree zero -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII

universe u

open scoped Simplicial
open _root_.AlgebraicTopology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace OrderedCech

variable {X : TopCat.{u}} {ι κ τ : Type u}

variable {U : ι → Opens X} {V : κ → Opens X} {W : τ → Opens X}

attribute [local instance] has_ext

variable (F : X.Sheaf AddCommGrpCat.{u})

def comparisonZero (h : iSup U = ⊤) :
    group F.obj 0 U ≅ AddCommGrpCat.of (Sheaf.H.{u} F 0) :=
  (sectionsIso F h).symm ≪≫ (sheafZero F).symm

theorem comparisonZero_refine (h : iSup U = ⊤) (k : iSup V = ⊤) (r : Refinement U V) :
    pullH F.obj 0 r ≫ (comparisonZero F k).hom = (comparisonZero F h).hom := by
  apply (cancel_epi (sectionsIso F h).hom).mp
  rw [← Category.assoc,sections_refine F r h k]
  simp [comparisonZero]

theorem comparisonZero_exists :
    ∃! f : definition_3_77 F.obj 0 ⟶ AddCommGrpCat.of (Sheaf.H.{u} F 0),
      ∀ {κ : Type u} (V : κ → Opens X) (k : iSup V = ⊤),
        leg F.obj 0 k ≫ f = (comparisonZero F k).hom :=
  universal F.obj 0 (fun _ k ↦ (comparisonZero F k).hom)
    (fun h k r ↦ comparisonZero_refine F h k r)

def globalZero := (comparisonZero_exists F).choose

theorem globalZero_leg (h : iSup U = ⊤) :
    leg F.obj 0 h ≫ globalZero F = (comparisonZero F h).hom :=
  (comparisonZero_exists F).choose_spec.1 U h

def coarse (X : TopCat.{u}) (_ : PUnit.{u+1}) : Opens X := ⊤

theorem coarse_total (X : TopCat.{u}) : iSup (coarse X) = ⊤ := by
  apply top_unique
  exact le_iSup (coarse X) PUnit.unit

def theorem_3_79_zero : definition_3_77 F.obj 0 ≅ AddCommGrpCat.of (Sheaf.H.{u} F 0) where
  hom := globalZero F
  inv := (comparisonZero F (coarse_total X)).inv ≫ leg F.obj 0 (coarse_total X)
  hom_inv_id := by
    apply colimit.hom_ext
    intro A
    let r : Refinement (coarse X) A.family := ⟨fun _ ↦ PUnit.unit,fun _ ↦ le_top⟩
    have he : (comparisonZero F (coarse_total X)).inv ≫ pullH F.obj 0 r =
        (comparisonZero F A.total).inv := by
      apply (cancel_mono (comparisonZero F A.total).hom).mp
      rw [Category.assoc,comparisonZero_refine F (coarse_total X) A.total r,Iso.inv_hom_id,Iso.inv_hom_id]
    rw [← leg_small,← Category.assoc,globalZero_leg,Category.comp_id,
      ← leg_refine F.obj 0 (coarse_total X) A.total r,← Category.assoc _ (pullH _ _ _),he,
      Iso.hom_inv_id_assoc]
  inv_hom_id := by rw [Category.assoc,globalZero_leg,Iso.inv_hom_id]

end OrderedCech

end ANNS.ChapterII
