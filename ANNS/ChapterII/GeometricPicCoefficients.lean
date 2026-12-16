module

public import ANNS.ChapterII.GeometricPicTopological
public import ANNS.ChapterII.GeometricPicSmoothFrames
public import ANNS.ChapterII.FramePullbackFunctor

/-! # ANNS II.3.104. Extending from smooth functions to continuous functions forgets the smooth atlas. -/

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

open FramePullback (onUnits picMap)
open ContinuousAtlas

theorem pullGlobal_overId {A B : AbSheaf S} (g : A ⟶ B) (z : Global A 1) :
    BaseMap.pullGlobal (𝟙 S) (G := B) g 1 z = globalCoeff g 1 z := by
  obtain ⟨W,a,rfl⟩ := global_rep A 1 z
  obtain ⟨u,hu,rfl⟩ := cl_surj a
  rw [BaseMap.pullGlobal_leg,BaseMap.cl_onC,globalCoeff_leg,cl_cm]
  rfl

namespace Smooth
open ContinuousAtlas.Smooth
open SmoothExponentialSequence (forgetUnits)
variable (H : Type) [NormedAddCommGroup H] [NormedSpace ℝ H]
    (S : TopCat.{0}) [ChartedSpace H S]

def inclusion : Continuous.CT S ⟶ CM H S :=
  induce (B := smoothRing H S) (C := Functions.continuous S) (𝟙 S)
    (fun _ _ h ↦ (smoothRing H S).cont h)

variable [IsManifold 𝓘(ℝ,H) ∞ S]

theorem units_inclusion :
    (smooth_matches H S).sheafIso.hom ≫ forgetUnits H S =
      onUnits (inclusion H S) ≫ (BaseMap.push (𝟙 S)).map (continuous_matches S).sheafIso.hom := by
  ext U z
  apply Subtype.ext
  funext x
  exact Additive.toMul.injective (Units.ext rfl)

theorem cech_inclusion (p : Pic (CM H S)) :
    (continuous_matches S).cech (picMap (inclusion H S) p) =
      globalCoeff (forgetUnits H S) 1 ((smooth_matches H S).cech p) :=
  ((smooth_matches H S).pull_cech (continuous_matches S) (inclusion H S)
    (forgetUnits H S) (units_inclusion H S) p).trans (pullGlobal_overId _ _)

theorem derived_inclusion (p : Pic (CM H S)) :
    (continuous_matches S).derived (picMap (inclusion H S) p) =
      Sheaf.H.map (forgetUnits H S) 1 ((smooth_matches H S).derived p) := by
  rw [Matches.derived_apply,Matches.derived_apply,cech_inclusion,global_natural]

variable {H S}

theorem inclusion_atlas (b : Presented H S) :
    picMap (inclusion H S) (ofData (atlas b)) = ofData (Continuous.atlas b.val) := by
  apply (continuous_matches S).derived.injective
  rw [derived_inclusion,atlas_derived,smoothClass_forget,Matches.derived_apply]
  exact congrArg (globalMap (ExponentialSequence.units S) 1) (Continuous.atlas_class b.val).symm

variable [FiniteDimensional ℝ H] [T2Space S] [SigmaCompactSpace S]

theorem toContinuous_eq (p : Pic (CM H S)) :
    toContinuous H S p = picMap (inclusion H S) p := by
  obtain ⟨b,hb⟩ := Quotient.exists_rep (smoothLines H S p)
  have he : ofData (atlas b) = p :=
    (smoothLines H S).injective ((smoothLines_atlas b).trans hb)
  rw [← he,toContinuous_atlas,inclusion_atlas]

theorem forget_bijective : Function.Bijective (picMap (inclusion H S)) := by
  have he : (picMap (inclusion H S) : Pic (CM H S) → Pic (Continuous.CT S)) =
      toContinuous H S := funext (fun p ↦ (toContinuous_eq p).symm)
  rw [he]
  exact (toContinuous H S).bijective

end Smooth

end ANNS.ChapterII.Ringed.GeometricPic
