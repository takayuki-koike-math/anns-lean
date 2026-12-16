module

public import ANNS.ChapterII.MilnorCech
public import ANNS.ChapterII.ProjectiveCechProjection

/-! # ANNS II.3.119. The projection formula for the Milnor surjection -/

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

namespace Comparison

open HomologicalComplex CategoryTheory.Abelian
attribute [local instance] has_ext
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 150000

namespace Towers

theorem eval_pi (S : ShortComplex objects.{u}) (i : ℕᵒᵖ) :
    (S.map (atStage i)).homologyπ ≫ (S.mapHomologyIso (atStage i)).hom =
      (S.mapCyclesIso (atStage i)).hom ≫ (atStage i).map S.homologyπ := by
  let F := atStage i
  let h := S.homologyData.left
  have he : S.homologyπ = h.cyclesIso.hom ≫ h.π :=
    h.leftHomologyπ_comp_leftHomologyIso_hom
  have hm : (h.map F).cyclesIso.hom =
      (S.mapCyclesIso F).hom ≫ F.map h.cyclesIso.hom := by
    rw [← cancel_mono (F.map h.i),Category.assoc,← F.map_comp,
      h.cyclesIso_hom_comp_i,S.mapCyclesIso_hom_iCycles]
    exact (h.map F).cyclesIso_hom_comp_i
  change _ ≫ (h.map F).homologyIso.hom = (S.mapCyclesIso F).hom ≫ F.map S.homologyπ
  erw [(h.map F).homologyπ_comp_homologyIso_hom,hm,he,F.map_comp,Category.assoc]

open ResolutionCycles

variable (K : CochainComplex objects.{u} ℕ) (n : ℕ) (i : ℕᵒᵖ)

theorem cycle_projection :
    (cyclesComparison inverseLimit K n).hom ≫ cyclesMap (stageProjection K i) n ≫
      ((K.sc n).mapCyclesIso (atStage i)).hom = limit.π (K.cycles n) i := by
  rw [← cancel_mono ((atStage i).map (K.iCycles n)),Category.assoc,Category.assoc]
  erw [ShortComplex.mapCyclesIso_hom_iCycles,cyclesMap_i,
    ← Category.assoc,cyclesComparison_i]
  exact limMap_π (K.iCycles n) i

theorem milnor_projection (p : (together K).homology n ⟶ inverseLimit.obj (K.homology n))
    (hp : quotientMap K n ≫ p = inverseLimit.map (K.homologyπ n)) :
    p ≫ limit.π (K.homology n) i =
      homologyMap (stageProjection K i) n ≫ ((K.sc n).mapHomologyIso (atStage i)).hom := by
  rw [← cancel_epi (quotientMap K n),← Category.assoc,hp]
  refine (limMap_π (K.homologyπ n) i).trans ?_
  unfold quotientMap
  erw [Category.assoc,homologyπ_naturality_assoc,eval_pi]
  erw [← cycle_projection K n i]
  simp only [Category.assoc]
  rfl

end Towers

end Comparison

end OrderedCech

end ANNS.ChapterII
