module

public import ANNS.ChapterIII.AdjunctionGauge

/-! # ANNS III.2.145 and Exercise III.3(i). A transition rule for the tensor product of two holomorphic lines -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Adjunction

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.ChapterII.SheafModules
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Descent
variable {R : LocRingSpC}


open scoped Manifold ContDiff
open HolBundle HolBundle.Line
variable {X Y : TopCat.{0}} {A : ComplexGeometry.Atlas X} {B : ComplexGeometry.Atlas Y}
    {F : Y → X}

variable {ι : Type} {W : ι → Opens X} (u : ι → X → ℂ)
    (hu : ∀ i,∀ x ∈ W i, A.Good (u i) x) (hn : ∀ i,∀ x ∈ W i,u i x ≠ 0)

include hu hn in
theorem product_rule (L M N : HolBundle.Object A 1) (c : iSup W = ⊤)
    (r : ChangeIndex L W) (s : ChangeIndex M W) (t : ChangeIndex N W)
    (he : ∀ i j (x : X),x ∈ W i → x ∈ W j →
      u j x * (L.data.transition (r.index i) (r.index j) x).val 0 0 =
        u i x * ((M.data.transition (s.index i) (s.index j) x).val 0 0 *
          (N.data.transition (t.index i) (t.index j) x).val 0 0)) :
    Line.cl L = Line.cl M + Line.cl N := by
  apply (remark_3_104 _).injective
  rw [map_add]
  change cechIso A (bundleClass L) = cechIso A (bundleClass M) + cechIso A (bundleClass N)
  rw [pulled_cech L r c,pulled_cech M s c,pulled_cech N t c,← map_add,← cl_add]
  refine congrArg _ (Eq.symm (gauge_compare u hu hn _ _ _ _ ?_))
  intro i j x
  change u j x.val * readUnit (A:=A) (pulled L r ![i,j]) x =
    u i x.val * (readUnit (A:=A) (pulled M s ![i,j]) x *
      readUnit (A:=A) (pulled N t ![i,j]) x)
  rw [pulled_value,pulled_value,pulled_value]
  exact he i j x.val (x.property 0) (x.property 1)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Adjunction