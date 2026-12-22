module

public import ANNS.ChapterIII.RemmertCut

/-! # ANNS III.2.184. Local Stein factor fibres equal the global equivalence classes -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1410000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.RemmertModel

open Set Filter
open Oka Oka.Grauert Oka.Grauert.AnalyticSpace Oka.Transfer Oka.Stein
open scoped Topology
variable {X Y Z : AnalyticSpace} {I : Type} [Fintype I]
variable {p : X} {U : Opens X} {L : Set X}
variable (H : Forster.HolomorphicallyConvex X)
variable (f : X ⟶ Y) (U : Opens X) (D : Opens Y) {L : Set X}
variable (c : IsCompact L) (e : (U : Set X) = L ∩ f.base ⁻¹' D)

variable (l : ∀ x y, pointMap X x = pointMap X y → f.base x = f.base y)

include H c l in
theorem lift_point (x y : U) (k : pointMap X x.val = pointMap X y.val) :
    SteinFactor.point (cutMap f U D e).base x = SteinFactor.point (cutMap f U D e).base y := by
  let V := Fiber (pointMap X) (pointMap X y.val)
  let b : V → U := fun t => ⟨t.val,saturated H f U D c e l y t.val
    (show pointMap X t.val = pointMap X y.val from t.property).symm⟩
  let g := (cutMap f U D e).base
  have a (t : V) : g (b t) = g y := Subtype.ext ((cut_apply f U D e (b t)).trans
    ((l t.val y.val t.property).trans (cut_apply f U D e y).symm))
  let m (t : V) : FibrePairs.points univ g (g y) := ⟨b t,trivial,a t⟩
  have j : Continuous m := (continuous_subtypeVal.subtype_mk _).subtype_mk _
  have : ConnectedSpace V := isConnected_iff_connectedSpace.mp
    (Convexity.connected (reduced_convex H) X.atlas _)
  let t : V := ⟨x.val,k⟩
  let u : V := ⟨y.val,rfl⟩
  have z := (isPreconnected_univ.image m j.continuousOn).subset_connectedComponent
    (mem_image_of_mem m (mem_univ u)) (mem_image_of_mem m (mem_univ t))
  exact (SteinFactor.sheet_mk (m t)).symm.trans ((congrArg (SteinFactor.sheet g (g y))
    (ConnectedComponents.coe_eq_coe'.mpr z)).trans (SteinFactor.sheet_mk (m u)))

include H c l in
theorem same (x y : U) :
    (SteinModel.first (cutMap f U D e) (cut_proper f U D c e)).base x =
      (SteinModel.first (cutMap f U D e) (cut_proper f U D c e)).base y ↔
      pointMap X x.val = pointMap X y.val := by
  refine ⟨fun k => ?_,lift_point H f U D c e l x y⟩
  let g := cutMap f U D e
  let j := (OpenPart.inclusion (X := X) U).hol
  apply (Convexity.same _ _ _).mpr
  intro s
  have u := SteinFactor.constant_on_components (OpenPart.space U).atlas (OpenPart.space D).atlas
    g.hol (cut_proper f U D c e) x y k (SteinFactor.pullGlobal j s)
  exact (SteinFactor.val_pull j s x).symm.trans (u.trans (SteinFactor.val_pull j s y))

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.RemmertModel
