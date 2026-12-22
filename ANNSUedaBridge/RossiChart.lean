module

public import ANNSUedaBridge.InteriorStein

/-! # ANNS IV.6.15. The structure sheaf on a restricted surface and its point values -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

open CategoryTheory TopologicalSpace Opposite
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open ANNS.ChapterIV.SmoothCurve
open AlgebraicGeometry AlgebraicGeometry.LocallyRingedSpace.IsOpenImmersion
open scoped Classical Manifold ContDiff
namespace RossiTest
open Functions
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] {L : ComplexGeometry.Atlas X}
    {W U : Opens X} {V : Opens W} {C : Set X}

/-- Space and sections are taken on the open subspace used in III.2.188. -/
abbrev surface (L : ComplexGeometry.Atlas X) (W : Opens X) := L.object.restrict W
abbrev Sec (L : ComplexGeometry.Atlas X) {W : Opens X} (V : Opens W) :=
  Ringed.Sections (surface L W).space V

abbrev pt (L : ComplexGeometry.Atlas X) (x : V) : Sec L V →+* ℂ :=
  (surface L W).value x

omit [ChartedSpace (ℂ × ℂ) X] [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] in
theorem pt_res {V' : Opens W} (i : V ≤ V') (s : Sec L V') (x : V) :
    pt L x ((surface L W).space.presheaf.map (homOfLE i).op s) = pt L (V:=V') ⟨x.val,i x.property⟩ s :=
  (surface L W).value_res i s x

/-- Holomorphic functions on a larger ambient open yield sections on every subpatch. -/
def onOpen (e : SurfaceMatch L) (k : ∀ x : W, x ∈ V → x.val ∈ U) (a : space U) : Sec L V :=
  let f := LocRingSpC.inclusion L.object W
  let i : V ≤ (Opens.map f.val.base).obj U := fun x hx => k x hx
  let t := L.ofGood U (lift a.val) fun _ hx =>
    (e _ _).mpr ((regular a).contMDiffAt (U.isOpen.mem_nhds hx))
  (surface L W).space.presheaf.map (homOfLE i).op (f.val.c.app (op U) t)

theorem pt_onOpen (e : SurfaceMatch L) (k : ∀ x : W, x ∈ V → x.val ∈ U)
    (a : space U) (x : V) :
    pt L x (onOpen e k a) = ev x.val.val (k x.val x.property) a := by
  let f := LocRingSpC.inclusion L.object W
  let i : V ≤ (Opens.map f.val.base).obj U := fun x hx => k x hx
  let t := L.ofGood U (lift a.val) fun _ hy =>
    (e _ _).mpr ((regular a).contMDiffAt (U.isOpen.mem_nhds hy))
  exact ((surface L W).value_res i (f.val.c.app (op U) t) x).trans
    ((LocRingSpC.remark_3_95 f (V:=U) ⟨x.val,i x.property⟩ t).trans
      ((ComplexGeometry.Atlas.value (A:=L) t ⟨x.val.val,k x.val x.property⟩).trans (value a (k x.val x.property))))

end RossiTest
end
end ANNS.ChapterIV.JetTopology
