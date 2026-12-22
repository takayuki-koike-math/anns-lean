module

public import ANNS.ChapterIII.UedaFlatFrames
public import ANNS.ChapterIII.UedaEuclidean
public import ANNS.ChapterIII.FlatLineCoordinates

/-! # ANNS III.2.204. Flat section norms and the actual Čech coboundary in coordinates -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.UedaEstimate.Bundle

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open Descent Descent.Frame OrderedCech OrderedCech.Comparison
open Set Function
open scoped Topology
attribute [local instance] OrderedCech.has_ext
open ComplexGeometry ComplexGeometry.AnalyticGeometry
open Potentials.FlatLines
open ANNS.ChapterIII.UedaEstimate.Cech
variable {X : TopCat.{0}} {J : Type} {U : J → Opens X}
variable (B : ComplexGeometry.Atlas X)
variable {M : Modules.Mod B.object.space.toRingedSpace}
variable (b : ∀ i, Frame M (U i)) {a : Edges U Torus}

def zeroValues (s : Cochains M U 0) (i : J) : X → ℂ :=
  ComplexGeometry.Atlas.extend (A := B) (W := U i) (zeroCoord b s i)

def oneValues (g : Cochains M U 1) (p : J × J) : X → ℂ :=
  ComplexGeometry.Atlas.extend (A := B) (W := doubles U p) (oneCoord b g p.1 p.2)

theorem zero_hol (s : Cochains M U 0) : Hol B U (zeroValues B b s) := by
  intro i x hx
  exact ComplexGeometry.Atlas.extend_good (A := B) (zeroCoord b s i) hx

theorem zero_value (s : Cochains M U 0) (i : J) (x : U i) :
    zeroValues B b s i x.val = B.object.value (U := U i) x (zeroCoord b s i) := by
  unfold zeroValues
  rw [ComplexGeometry.Atlas.extend_eq,ComplexGeometry.Atlas.value (A := B)]

theorem one_value (g : Cochains M U 1) (i j : J) (x : ↥(U i ⊓ U j)) :
    oneValues B b g (i,j) x.val = B.object.value x (oneCoord b g i j) := by
  change ComplexGeometry.Atlas.extend (A := B) (W := U i ⊓ U j) (oneCoord b g i j) x.val = _
  rw [ComplexGeometry.Atlas.extend_eq,ComplexGeometry.Atlas.value (A := B)]

theorem actual_delta (hu : iSup U = ⊤) (p : Presents (R := B.object) b hu a)
    (s : Cochains M U 0) (i j : J) (x : ↥(U i ⊓ U j)) :
    oneValues B b (differential M U s) (i,j) x.val =
      delta (transition a) (zeroValues B b s) (i,j) x.val := by
  rw [one_value,coordinate_delta,map_sub,map_mul,presentation_value b hu p]
  rw [FlatLine.value_res (X := B.object) (U := U j) inf_le_right x (zeroCoord b s j),
    FlatLine.value_res (X := B.object) (U := U i) inf_le_left x (zeroCoord b s i)]
  exact congrArg₂ (fun y z => transition a i j x.val * y - z)
    (zero_value B b s j ⟨x.val,x.property.2⟩).symm
    (zero_value B b s i ⟨x.val,x.property.1⟩).symm

theorem sizes_congr {a c : J → X → ℂ} (h : ∀ i x, x ∈ U i → a i x = c i x) :
    sizes U a = sizes U c := by
  unfold sizes
  congr 1
  ext r
  exact exists_congr fun i => exists_congr fun x => and_congr_right fun hx => by rw [h i x hx]

theorem delta_sizes (hu : iSup U = ⊤) (p : Presents (R := B.object) b hu a)
    (s : Cochains M U 0) :
    sizes (doubles U) (oneValues B b (differential M U s)) =
      sizes (doubles U) (delta (transition a) (zeroValues B b s)) := by
  apply sizes_congr
  rintro ⟨i,j⟩ x hx
  exact actual_delta B b hu p s i j ⟨x,hx⟩

end ANNS.ChapterIII.UedaEstimate.Bundle

