module

public import ANNS.ChapterIII.IdealRestrictionExact
public import ANNS.ChapterII.CechBaseStalk

/-! # ANNS III.2.164. Inverse image after direct image for embeddings, on the underlying additive sheaf -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace AdditiveEmbedding

open TopCat.Presheaf ANNS.ChapterII.OrderedCech.Comparison
open BaseMap (adj push stalkUnit stalkUnit_germ pre)

variable {X Y : TopCat.{0}} (i : X ⟶ Y) (E : X.Sheaf AddCommGrpCat.{0})

theorem counit_stalk (y : X) :
    (stalkUnit i ((push i).obj E) y).hom ≫
      (stalkFunctor AddCommGrpCat.{0} y).map ((adj i).counit.app E).hom =
      stalkPushforward AddCommGrpCat i E.obj y := by
  apply stalk_hom_ext ((push i).obj E).obj
  intro U hu
  refine Eq.trans ?_ (stalkPushforward_germ AddCommGrpCat i E.obj U y hu).symm
  apply ConcreteCategory.hom_ext
  intro s
  rw [ConcreteCategory.comp_apply,ConcreteCategory.comp_apply,stalkUnit_germ]
  refine Eq.trans (stalkFunctor_map_germ_apply (pre i U) y hu
    ((adj i).counit.app E).hom (BaseMap.sec i (BaseMap.unit i ((push i).obj E)) U s)) ?_
  have e := congrArg (fun t : (push i).obj E ⟶ (push i).obj E ↦ t.hom.app (op U))
    ((adj i).right_triangle_components E)
  exact congrArg (TopCat.Presheaf.germ E.obj (pre i U) y hu) (ConcreteCategory.congr_hom e s)

theorem counit_iso (hi : Topology.IsInducing i) : IsIso ((adj i).counit.app E) := by
  rw [isIso_iff_stalkFunctor_map_iso]
  intro y
  have : IsIso (stalkPushforward AddCommGrpCat i E.obj y) :=
    stalkPushforward.stalkPushforward_iso_of_isInducing _ hi E.obj y
  have h : IsIso ((stalkUnit i ((push i).obj E) y).hom ≫
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map ((adj i).counit.app E).hom) := by
    rw [counit_stalk]
    exact this
  exact IsIso.of_isIso_comp_left (stalkUnit i ((push i).obj E) y).hom
    ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map ((adj i).counit.app E).hom)

end AdditiveEmbedding

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
