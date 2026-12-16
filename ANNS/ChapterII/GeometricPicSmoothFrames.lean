module

public import ANNS.ChapterII.GeometricPicSmooth
public import ANNS.ChapterII.GeometricPicContinuous

/-! # ANNS II.3.104. Frame independence and compatibility with forgetting smoothness. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.GeometricPic

open Descent Modules
open InternalHom (space)
open GeometricDescent (atPoint smoothRing)
open OrderedCech OrderedCech.Comparison
open Transition (UnitGroup)
open scoped Manifold ContDiff Classical
attribute [local instance] has_ext
variable {S : TopCat.{0}} {B : Functions S} {U V : Opens S} {P : AddLocal S UnitGroup}

namespace Smooth
open CousinData ContinuousAtlas ContinuousAtlas.Smooth
open SmoothExponentialSequence (forgetUnits)
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [ChartedSpace H S] [IsManifold 𝓘(ℝ,H) ∞ S] {M : Modules.Mod (CM H S)}

theorem smoothEdges_fromFrames (b : Framing M) :
    smoothEdges (fromFrames b).property = (smooth_matches H S).entries b := by
  apply forget_injective (E := H) (X := S) (U := b.family) 1
  let a := (smooth_matches H S).entries b
  have ha : d (SmoothExponentialSequence.units H S) b.family 1 a = 0 := (smooth_matches H S).closed b
  exact edges_data (G := ℂˣ) b.total (cm b.family (forgetUnits H S) 1 a)
    (by rw [d_cm,ha,map_zero])

theorem derived_apply (h : Modules.Invertible M) (b : Framing M) :
    (smooth_matches H S).derived (lineClass M h) = smoothClass (fromFrames b).property := by
  rw [Matches.derived_apply,Matches.cech_entries _ b h,global_apply]
  exact congrArg (kappa (SmoothExponentialSequence.units H S) 1 b.total)
    (cl_eq_mk _ _ _ _ (smoothEdges_fromFrames b).symm)

variable [FiniteDimensional ℝ H] [T2Space S] [SigmaCompactSpace S]

theorem smoothLines_apply (h : Modules.Invertible M) (b : Framing M) :
    smoothLines H S (lineClass M h) = smoothBundleClass (fromFrames b) := by
  apply (smoothAddEquiv H S).injective
  rw [smoothLines,AddEquiv.trans_apply,AddEquiv.apply_symm_apply]
  exact derived_apply h b

def toContinuous (H : Type) [NormedAddCommGroup H] [NormedSpace ℝ H]
    (S : TopCat.{0}) [ChartedSpace H S] [IsManifold 𝓘(ℝ,H) ∞ S]
    [FiniteDimensional ℝ H] [T2Space S] [SigmaCompactSpace S] :
    Pic (CM H S) ≃+ Pic (Continuous.CT S) :=
  ((smoothLines H S).trans (forgetAddEquiv H S)).trans (Continuous.continuousLines S).symm

theorem toContinuous_atlas (c : Presented H S) :
    toContinuous H S (ofData (atlas c)) = ofData (Continuous.atlas c.val) := by
  apply (Continuous.continuousLines S).injective
  rw [toContinuous,AddEquiv.trans_apply,AddEquiv.apply_symm_apply,AddEquiv.trans_apply,
    smoothLines_atlas,forgetAddEquiv_apply,Continuous.continuousLines_atlas]

theorem chern_toContinuous [ParacompactSpace S] (p : Pic (CM H S)) :
    Continuous.chern S (toContinuous H S p) = chern H S p := by
  rw [Continuous.chern_lines,chern_lines,toContinuous,AddEquiv.trans_apply,
    AddEquiv.apply_symm_apply,AddEquiv.trans_apply,smoothChern_forget]

end Smooth

end ANNS.ChapterII.Ringed.GeometricPic
