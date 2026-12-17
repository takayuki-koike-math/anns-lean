module

public import ANNS.ChapterIII.CanonicalTransition
public import ANNS.ChapterIII.HolomorphicOmega

/-! # ANNS p.409. The canonical line sheaf and the local frame of decomposable holomorphic forms. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

open Atlas Bundle HolBundle Matrix
open scoped Bundle CousinData.Vector

namespace Tangent

variable {A : Atlas X} (h : A.Pure n)

open HolBundle.Presentation exteriorPower

def canonicalIso : (canonical h).sheaf ≅ omega h n :=
  (canonical h).data.sheafIso _ (Exterior.asExterior (cotangent h).data)

theorem holomorphic_wedge {x : X} (u : ∀ z, Fin k → (cotangent h).V z)
    (hu : ∀ i, (cotangent h).data.Good (fun z ↦ u z i) x) :
    (forms h k).data.Good (fun z ↦ ιMulti ℂ k (u z)) x :=
  Exterior.wedge_good (cotangent h).data hu

def dzWedge (p : X) (k : ℕ) : (forms h k).data.Frame (window h p) :=
  (forms h k).data.localFrame p

theorem dzWedge_coords (p : X) (y : window h p) (a : Fin k → (cotangent h).V y.val)
    (i : Fin (n.choose k)) :
    (forms h k).data.read p y.val (ιMulti ℂ k a) i =
      (Matrix.of fun l j ↦ (cotangent h).data.read p y.val (a l)
        (Set.powersetCard.ofFinEmbEquiv.symm (Exterior.ordering n k i) j)).det := by
  rw [(Exterior.coordinates (cotangent h).data k).read_eq (i := p) y.property]
  change Exterior.pack n k
    (exteriorPower.map k ((cotangent h).data.read p y.val) (ιMulti ℂ k a)) i = _
  rw [map_apply_ιMulti,Exterior.pack_apply]
  rfl

theorem zero_above_dimension (E : Object A m) (hk : n < k) (x : X) :
    Subsingleton ((valued h k E).V x) := by
  let B := (valued h k E).data
  obtain ⟨i,hi⟩ := B.cover x
  have hz : n.choose k * m = 0 := by rw [Nat.choose_eq_zero_of_lt hk,zero_mul]
  have hs : Subsingleton (H (n.choose k * m)) := by rw [hz]; infer_instance
  exact (B.frameEquiv i x hi).injective.subsingleton

end Tangent

end ANNS.ChapterIII.ComplexGeometry
