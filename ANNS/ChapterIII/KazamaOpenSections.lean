module

public import ANNS.ChapterIII.KazamaSections
public import ANNS.ChapterIII.OpenRegularity

/-! # ANNS III.2.203. Identifying holomorphic functions in the open atlas with ambient sections -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama.OpenModel

set_option backward.defeqAttrib.useBackward true
open Set Filter Function Metric ANNS Topology
open scoped Topology
open ComplexGeometry ComplexTangent ANNS.ChapterII.Ringed
open ComplexGeometry.AnalyticGeometry ANNS.ChapterIII.Coherence
open Suspension
variable {X : Type} [TopologicalSpace X] (L : Atlas X)
variable (U W : Opens X) {V : Opens X}

def inside : Opens U := ⟨Subtype.val ⁻¹' W,W.isOpen.preimage continuous_subtypeVal⟩

theorem inside_mem (x : U) : x ∈ inside U W ↔ x.val ∈ W := Iff.rfl

theorem inside_inf (V : Opens X) : inside U (W ⊓ V) = inside U W ⊓ inside U V := rfl

theorem inside_sup (V : Opens X) : inside U (W ⊔ V) = inside U W ⊔ inside U V := rfl

theorem inside_top : inside U U = ⊤ := top_unique fun x _ => x.property

def lower (s : L.Ring W) : (L.openAtlas U).Ring (inside U W) :=
  (L.openAtlas U).ofGood _ (Atlas.extend s ∘ Subtype.val)
    (fun _ h => (Atlas.good_open (w:=Atlas.extend s) (fun _ => rfl)).mpr
      (Atlas.extend_good s h))

theorem lower_val (s : L.Ring W) (x : inside U W) :
    (lower L U W s).val x = s.val ⟨x.val.val,x.property⟩ :=
  Atlas.extend_eq s ⟨x.val.val,x.property⟩

def outer (s : (L.openAtlas U).Ring (inside U W)) (x : X) : ℂ :=
  if hx : x ∈ U then Atlas.extend s ⟨x,hx⟩ else 0

theorem outer_at (s : (L.openAtlas U).Ring (inside U W)) (x : U) :
    outer L U W s x.val = Atlas.extend s x := dite_eq_left x.property

def raise (i : W ≤ U) (s : (L.openAtlas U).Ring (inside U W)) : L.Ring W :=
  L.ofGood _ (outer L U W s) (fun x h =>
    (Atlas.good_open (A:=L) (U:=U) (p:=⟨x,i h⟩) (outer_at L U W s)).mp
      (Atlas.extend_good s h))

theorem raise_val (i : W ≤ U) (s : (L.openAtlas U).Ring (inside U W)) (x : W) :
    (raise L U W i s).val x = s.val ⟨⟨x.val,i x.property⟩,x.property⟩ :=
  (outer_at L U W s ⟨x.val,i x.property⟩).trans
    (Atlas.extend_eq s ⟨⟨x.val,i x.property⟩,x.property⟩)

def identify (i : W ≤ U) : L.Ring W ≃+* (L.openAtlas U).Ring (inside U W) where
  toFun := lower L U W
  invFun := raise L U W i
  left_inv s := Subtype.ext (funext fun x => (raise_val L U W i _ x).trans (lower_val L U W s _))
  right_inv s := Subtype.ext (funext fun x => (lower_val L U W _ x).trans (raise_val L U W i s _))
  map_add' s t := Subtype.ext (funext fun x => (lower_val L U W (s+t) x).trans
    (congrArg₂ (·+·) (lower_val L U W s x) (lower_val L U W t x)).symm)
  map_mul' s t := Subtype.ext (funext fun x => (lower_val L U W (s*t) x).trans
    (congrArg₂ (·*·) (lower_val L U W s x) (lower_val L U W t x)).symm)

end ANNS.ChapterIII.Kazama.OpenModel

