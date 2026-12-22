module

public import ANNS.ChapterIII.KazamaCompactZero

/-! # ANNS III.2.205–207. Genuine scalar sections, point values, compact-open topology and derived H⁰ -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FiberExpansion.Scalar

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6000
open Set Function Filter Topology ComplexGeometry ComplexGeometry.AnalyticGeometry
open ANNS.ChapterII.Ringed ANNS.ChapterIII.SectionTopology ANNS.ChapterIII.Bumping
open scoped ANNS.ChapterIII.SectionTopology Topology
variable {Y : Type} [TopologicalSpace Y] (L : ComplexGeometry.Atlas Y)
variable (S : IsComplexSpace L.object)
variable {W U : Opens Y} {x : Y}

abbrev unitSheaf := SheafOfModules.unit (ComplexGeometry.structureSheaf L.object)

abbrev O (W : Opens Y) :=
  Oka.Transfer.Sec (SheafOfModules.unit (OkaSpace.analytic S).R) W

def ring (f : O L S W) : L.Ring W := f
def value (f : O L S W) (x : W) : ℂ := (ring L S f).val x
def extend (f : O L S W) : Y → ℂ := Atlas.extend (ring L S f)

theorem ext {f g : O L S W} (h : ∀ x, value L S f x = value L S g x) : f = g :=
  show ring L S f = ring L S g from Subtype.ext (funext h)

theorem value_add (f g : O L S W) (x : W) :
    value L S (f+g) x = value L S f x + value L S g x := rfl

theorem value_sub (f g : O L S W) (x : W) :
    value L S (f-g) x = value L S f x - value L S g x := rfl

theorem value_smul (c : ℂ) (f : O L S W) (x : W) :
    value L S (c • f) x = c * value L S f x := rfl

theorem value_res (h : U ≤ W) (f : O L S W) (x : U) :
    value L S (Oka.Transfer.rst (unitSheaf L) h f) x =
      value L S f ⟨x.val,h x.property⟩ := rfl

theorem extend_eq (f : O L S W) (x : W) :
    extend L S f x.val = value L S f x := Atlas.extend_eq (ring L S f) x

theorem good (f : O L S W) (hx : x ∈ W) : L.Good (extend L S f) x :=
  Atlas.extend_good (ring L S f) hx

def make (W : Opens Y) (f : Y → ℂ) (h : ∀ y ∈ W, L.Good f y) : O L S W :=
  L.ofGood W f h

theorem make_apply (W : Opens Y) (f : Y → ℂ) (h : ∀ y ∈ W, L.Good f y) (x : W) :
    value L S (make L S W f h) x = f x := rfl

theorem continuous (f : O L S W) : Continuous (value L S f) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  exact ((good L S f x.property).continuousAt.comp (continuous_subtypeVal.continuousAt (x:=x))).congr
    (Eventually.of_forall fun y => extend_eq L S f y)

def functions (W : Opens Y) : O L S W →ₗ[ℂ] C(W,ℂ) where
  toFun f := ⟨value L S f,continuous L S f⟩
  map_add' f g := ContinuousMap.ext (value_add L S f g)
  map_smul' c f := ContinuousMap.ext (value_smul L S c f)

abbrev compact (W : Opens Y) : TopologicalSpace (O L S W) :=
  TopologicalSpace.induced (functions L S W) inferInstance

theorem embedding (W : Opens Y) :
    let _ := compact L S W
    IsEmbedding (functions L S W) := by
  let _ := compact L S W
  exact ⟨⟨rfl⟩,fun _ _ e => ext L S fun x => congrArg (fun f : C(W,ℂ) => f x) e⟩

abbrev cohomology (W : Opens Y) (n : ℕ) := Bump.H (unitSheaf L) W n
abbrev scalars (W : Opens Y) (n : ℕ) : Module ℂ (cohomology L W n) :=
  Bump.scalars (unitSheaf L) W n

attribute [local instance] scalars

def identify (W : Opens Y) : cohomology L W 0 ≃ₗ[ℂ] O L S W :=
  Kazama.Suspension.HZeroSections (X:=OkaSpace.analytic S) (unitSheaf L) W

abbrev zeroTopology (W : Opens Y) : TopologicalSpace (cohomology L W 0) :=
  let _ := compact L S W
  Kazama.Suspension.via (identify L S W).symm

def zeroIso (W : Opens Y) :
    let _ := compact L S W
    let _ := zeroTopology L S W
    cohomology L W 0 ≃L[ℂ] O L S W :=
  let _ := compact L S W
  let _ := zeroTopology L S W
  (Kazama.Suspension.viaIso (identify L S W).symm).symm

end ANNS.ChapterIII.FiberExpansion.Scalar
