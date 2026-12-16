module

public import ANNS.ChapterII.GeometricPicAtlas

/-! # ANNS II.3.104. Smooth units, transition functions and the Picard group. -/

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
open OrderedCech.TopologicalComparison
abbrev CM (H : Type) [NormedAddCommGroup H] [NormedSpace ℝ H]
    (S : TopCat.{0}) [ChartedSpace H S] := space (smoothRing H S)
variable (H : Type) [NormedAddCommGroup H] [NormedSpace ℝ H]
    (S : TopCat.{0}) [ChartedSpace H S] [IsManifold 𝓘(ℝ,H) ∞ S]

def remark_3_104_smooth : Pic (CM H S) ≃+ Global (SmoothExponentialSequence.units H S) 1 :=
  (smooth_matches H S).cech

variable {H S} {M : Modules.Mod (CM H S)}

def atlas (c : Presented H S) : Descent.Atlas (CM H S) :=
  (smooth_matches H S).toAtlas (total c.val.atlas.cocycle)
    (smoothEdges c.property) (smoothClosed c.property)

theorem atlas_derived (c : Presented H S) :
    (smooth_matches H S).derived (ofData (atlas c)) = smoothClass c.property :=
  (smooth_matches H S).derived_toAtlas _ _ _

def fromFrames (b : Framing M) : Presented H S :=
  let a := (smooth_matches H S).entries b
  let ha := (smooth_matches H S).closed b
  ⟨glue (G := ℂˣ) b.total (cm b.family (SmoothExponentialSequence.forgetUnits H S) 1 a)
     (by rw [d_cm]; exact (congrArg _ ha).trans (map_zero _)) ℂ,
   smoothData b.total a ha⟩

variable (H S) [FiniteDimensional ℝ H] [T2Space S] [SigmaCompactSpace S]

def smoothLines : Pic (CM H S) ≃+ Classes H S :=
  (smooth_matches H S).derived.trans (smoothAddEquiv H S).symm

def chern : Pic (CM H S) ≃+ Hs (GX S ℤ) 2 :=
  (smooth_matches H S).derived.trans (SmoothExponentialSequence.deltaExp H S 0)

variable {H S}

theorem smoothLines_atlas (c : Presented H S) :
    smoothLines H S (ofData (atlas c)) = smoothBundleClass c := by
  apply (smoothAddEquiv H S).injective
  rw [smoothLines,AddEquiv.trans_apply,AddEquiv.apply_symm_apply]
  exact atlas_derived c

theorem chern_lines (p : Pic (CM H S)) :
    chern H S p = smoothChern H S (smoothLines H S p) := by
  rw [smoothChern,AddEquiv.trans_apply,smoothLines,AddEquiv.trans_apply,AddEquiv.apply_symm_apply]
  rfl

end Smooth

end ANNS.ChapterII.Ringed.GeometricPic
