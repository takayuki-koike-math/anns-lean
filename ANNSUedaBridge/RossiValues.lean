module

public import ANNSUedaBridge.RossiChart

/-! # ANNS IV.6.15. Sections on the open surface as ambient holomorphic functions -/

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
variable {X : Type} [TopologicalSpace X] {L : ComplexGeometry.Atlas X}
    {W U : Opens X} {V : Opens W} {C : Set X}

abbrev spread (V : Opens W) : Opens X :=
  ⟨Subtype.val '' (V : Set W),W.isOpen.isOpenMap_subtypeVal _ V.isOpen⟩

theorem spread_iff (y : W) : y.val ∈ spread V ↔ y ∈ V := by
  constructor
  · rintro ⟨x,h,e⟩
    exact (show x = y from Subtype.ext e) ▸ h
  exact fun h => ⟨y,h,rfl⟩

theorem spread_le : spread V ≤ W := by
  rintro _ ⟨y,_,rfl⟩
  exact y.property

local instance openIncl (L : ComplexGeometry.Atlas X) (W : Opens X) :
    LocallyRingedSpace.IsOpenImmersion (LocRingSpC.inclusion L.object W).val :=
  LocallyRingedSpace.IsOpenImmersion.ofRestrict L.object.space (Opens.isOpenEmbedding (X := L.object.space.toTopCat) W)

def outside (s : Sec L V) : L.Ring (spread V) :=
  LocRingSpC.extend (LocRingSpC.inclusion L.object W) V s

theorem outside_pt (s : Sec L V) (x : V) :
    (outside s).val ⟨x.val.val,⟨x.val,x.property,rfl⟩⟩ = pt L x s :=
  (ComplexGeometry.Atlas.value (A:=L) (outside s) _).symm.trans
    (LocRingSpC.value_extend (LocRingSpC.inclusion L.object W) V s x)

theorem pt_ext {s t : Sec L V} (h : ∀ x : V, pt L x s = pt L x t) : s = t := by
  have e : outside s = outside t := by
    apply Subtype.ext
    funext x
    obtain ⟨_,⟨y,k,rfl⟩⟩ := x
    exact (outside_pt s ⟨y,k⟩).trans ((h ⟨y,k⟩).trans (outside_pt t ⟨y,k⟩).symm)
  let f := LocRingSpC.inclusion L.object W
  have i : IsIso (invApp f.val V) := inferInstance
  exact (ConcreteCategory.isIso_iff_bijective (invApp f.val V)).mp i |>.1 e

variable [ChartedSpace (ℂ × ℂ) X] [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X]

def ambient (e : SurfaceMatch L) (s : Sec L V) : space (spread V) :=
  ofFunction (spread V) (ComplexGeometry.Atlas.extend (outside s)) fun x hx =>
    ((e _ x).mp (ComplexGeometry.Atlas.extend_good (outside s) hx)).contMDiffWithinAt

theorem ambient_pt (e : SurfaceMatch L) (s : Sec L V) (x : V) :
    ev (U := spread V) x.val.val ⟨x.val,x.property,rfl⟩ (ambient e s) = pt L x s :=
  (ComplexGeometry.Atlas.extend_eq (outside s) ⟨x.val.val,⟨x.val,x.property,rfl⟩⟩).trans
    (outside_pt s x)

end RossiTest
end
end ANNS.ChapterIV.JetTopology
