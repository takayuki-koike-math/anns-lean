module

public import ANNS.ChapterII.FreeGermsLocal
public import ANNS.ChapterII.PullbackStalkGerm
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # ANNS II.3.103, Stacks 01C6. Pullback preserves local freeness without a finiteness assumption. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.FreeGerms

open Modules Descent Descent.Frame Twist Twist.LocalCoordinates SheafOfModules
open TensorStalk
open scoped Classical
universe u
variable {X : RingedSpace.{u}} {U V T D : Opens X} {M N : Modules.Mod X} {x : X} {I : Type u}


open PullbackStalk
variable {Y : RingedSpace.{u}} (f : Y ⟶ X)

def pull (p : FrameGerms.Data M U I) :
    FrameGerms.Data ((inverse f).obj M) (preimage f U) I where
  v i := pullSection f M U (p.v i)
  atPoint y hy :=
    letI := algebra f y
    ((p.atPoint (atBase f y) hy).baseChange (Y.presheaf.stalk y)).map (linearEquiv f y M)
  agree y hy i := by
    let := algebra f y
    rw [Module.Basis.map_apply,Module.Basis.baseChange_apply,p.agree]
    exact one_germ f y M (show atBase f y ∈ U from hy) _

def pullBasis (e : M.over U ≅ localFree U I) :
    ((inverse f).obj M).over (preimage f U) ≅ localFree (preimage f U) I :=
  localBasis (pull f (data e))

theorem pull_generator (e : M.over U ≅ localFree U I) (k : V ≤ U) (i : I) :
    StalkBasis.generator (pullBasis f e) ((Opens.map f.hom.base).map (homOfLE k)).le i =
      pullSection f M V (StalkBasis.generator e k i) := by
  rw [pullBasis,generator,StalkBasis.generator_res e le_rfl k,pullSection_res]
  rfl

theorem pull_locallyFree (h : Modules.LocallyFree M) :
    Modules.LocallyFree ((inverse f).obj M) := by
  apply locally_free_iff.mpr
  intro y
  obtain ⟨D,hd,I,⟨p⟩⟩ := locally_free_iff.mp h (atBase f y)
  exact ⟨preimage f D,hd,I,⟨pull f p⟩⟩

end ANNS.ChapterII.Ringed.FreeGerms
