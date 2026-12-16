module

public import ANNS.ChapterII.GeometricPicAtlas

/-! # ANNS II.3.104. The Picard group of continuous functions and the geometric line class on any space. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 280000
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

namespace Continuous
open CousinData ContinuousAtlas
open OrderedCech.TopologicalComparison
abbrev CT (S : TopCat.{0}) := space (Functions.continuous S)
variable {M : Modules.Mod (CT S)}

def remark_3_104_continuous (S : TopCat.{0}) :
    Pic (CT S) ≃+ Global (ExponentialSequence.units S) 1 := (continuous_matches S).cech

def continuousLines (S : TopCat.{0}) : Pic (CT S) ≃+ LineClass.Lines S :=
  (remark_3_104_continuous S).trans (lineAddEquiv S).symm

theorem closed_scalar (c : Presentation S ℂˣ ℂ) :
    d (ExponentialSequence.continuousValues S UnitGroup).sheaf (opens c.atlas.cocycle) 1
      (edges c.atlas.cocycle) = 0 := by
  have h := ContinuousAtlas.closed c.atlas.cocycle
  exact h

def atlas (c : Presentation S ℂˣ ℂ) : Descent.Atlas (CT S) :=
  (continuous_matches S).toAtlas (total c.atlas.cocycle) (edges c.atlas.cocycle) (closed_scalar c)

theorem atlas_class (c : Presentation S ℂˣ ℂ) :
    remark_3_104_continuous S (ofData (atlas c)) = cech c.atlas.cocycle :=
  (continuous_matches S).cech_toAtlas (total c.atlas.cocycle) (edges c.atlas.cocycle) (closed_scalar c)

theorem continuousLines_atlas (c : Presentation S ℂˣ ℂ) :
    continuousLines S (ofData (atlas c)) = bundleClass c := by
  apply (lineAddEquiv S).injective
  rw [continuousLines,AddEquiv.trans_apply,AddEquiv.apply_symm_apply]
  exact atlas_class c

def fromFrames (b : Framing M) : Presentation S ℂˣ ℂ :=
  glue (G := ℂˣ) b.total ((continuous_matches S).entries b) ((continuous_matches S).closed b) ℂ

theorem continuousLines_apply (h : Modules.Invertible M) (b : Framing M) :
    continuousLines S (lineClass M h) = bundleClass (fromFrames b) := by
  apply (lineAddEquiv S).injective
  rw [continuousLines,AddEquiv.trans_apply,AddEquiv.apply_symm_apply]
  exact ((continuous_matches S).cech_entries b h).trans
    (bundleEquiv_glue (G := ℂˣ) (F := ℂ) b.total _ ((continuous_matches S).closed b)).symm

theorem continuousLines_derived (p : Pic (CT S)) :
    lineSheafEquiv S (continuousLines S p) = (continuous_matches S).derived p := by
  change globalMap (ExponentialSequence.units S) 1 (lineAddEquiv S (continuousLines S p)) = _
  rw [continuousLines,AddEquiv.trans_apply,AddEquiv.apply_symm_apply]
  rfl

def chern (S : TopCat.{0}) [T2Space S] [ParacompactSpace S] :
    Pic (CT S) ≃+ Hs (GX S ℤ) 2 :=
  (continuous_matches S).derived.trans (ExponentialSequence.deltaExp S 0)

theorem chern_lines [T2Space S] [ParacompactSpace S] (p : Pic (CT S)) :
    chern S p = chernAddEquiv S (continuousLines S p) := by
  rw [← delta_lineSheafEquiv,continuousLines_derived]
  rfl

theorem chern_atlas [T2Space S] [ParacompactSpace S] (c : Presentation S ℂˣ ℂ) :
    chern S (ofData (atlas c)) = ContinuousAtlas.chern c.atlas.cocycle := by
  rw [chern_lines,continuousLines_atlas]
  rfl

end Continuous

end ANNS.ChapterII.Ringed.GeometricPic
