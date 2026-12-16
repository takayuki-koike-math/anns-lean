module

public import ANNS.ChapterII.CechDirectLimit
public import ANNS.ChapterII.CechGlobalSections

/-! # ANNS II.3.79. Naturality of the degree-zero comparison under every refinement -/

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

open HomologicalComplex
variable {U : ι → Opens X} {V : κ → Opens X} {W : τ → Opens X}

variable (F : X.Sheaf AddCommGrpCat.{u}) (r : Refinement U V)
    (hu : iSup U = ⊤) (hv : iSup V = ⊤)

theorem augmentation_refine :
    augmentation F U ≫ (chainMap F.obj r).f 0 = augmentation F V := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  funext t
  exact res_res F.obj (refine_le r t) le_top s

theorem zero_refine :
    (example_3_75 F U hu).hom ≫ onH F.obj r 0 = (example_3_75 F V hv).hom := by
  simp only [example_3_75,ResolutionCycles.augmentationIso,Iso.trans_hom,asIso_hom,onH,
    Category.assoc,homologyπ_naturality]
  rw [← Category.assoc]
  congr 1
  apply (cancel_mono ((complex F.obj V).iCycles 0)).mp
  rw [Category.assoc,cyclesMap_i,liftCycles_i_assoc,liftCycles_i,augmentation_refine]

def sectionsIso (hu : iSup U = ⊤) : F.obj.obj (op ⊤) ≅ group F.obj 0 U :=
  forgetZ.mapIso (example_3_75 F U hu)

theorem sections_refine :
    (sectionsIso F hu).hom ≫ pullH F.obj 0 r = (sectionsIso F hv).hom :=
  (forgetZ.map_comp _ _).symm.trans (congrArg forgetZ.map (zero_refine F r hu hv))

end OrderedCech

end ANNS.ChapterII
