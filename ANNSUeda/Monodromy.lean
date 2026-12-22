module

public import ANNSUeda.HolonomyOrder
public import ANNSUeda.NormalComparison
public import ANNSUeda.Linearization

/-! # ANNS IV.8.13. Normal monodromy, flat trivializations, and the finite-image case. -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}


variable [T2Space X]
open Ueda.Manuscript (surfaceCartanCore_from_anns)
variable (hs : Smooth C) (hc : IsCompact C)

namespace System
variable {J : Type} {Ω : Set X} (A : System C J Ω)

abbrev patches (i : J) : Set C := (Subtype.val : C → X) ⁻¹' A.domain i

omit [T2Space X] in
theorem patches_open (i : J) : IsOpen (A.patches i) :=
  (A.isOpen i).preimage continuous_subtypeVal

omit [T2Space X] in
theorem patches_cover (x : C) : ∃ i,x ∈ A.patches i := by
  obtain ⟨i,hi⟩ := mem_iUnion.mp (A.covers x.property)
  exact ⟨i,hi⟩

/-- The representation is obtained from path lifting for the discrete
circle bundle of the dual of I/I². -/
def monodromy (x : C) : FundamentalGroup C x →* Circle :=
  A.normalCocycle.holonomy A.patches A.patches_open A.patches_cover x

variable {A}

theorem Order.monodromy_iff (ha : A.Order 1) (hk : _root_.IsConnected C) (x : C) :
    Torsion hs hc ↔ Finite (A.monodromy x).range := by
  let _ := Ueda.Normalization.reducedCurve_locallyPathConnectedSpace C (hs.reduced hc.isClosed)
  let _ := isConnected_iff_connectedSpace.mp hk
  let _ : PathConnectedSpace C := PathConnectedSpace.of_locallyPathConnectedSpace
  exact (ha.torsion_iff hs hc).trans
    (Monodromy.finite_iff A.patches A.patches_open A.patches_cover A.normalCocycle x)

/-- For infinite image both sides are zero by the conventions for order
and cardinality in mathlib. -/
theorem Order.exponent_eq (ha : A.Order 1) (hk : _root_.IsConnected C) (x : C) :
    exponent hs hc = Nat.card (A.monodromy x).range := by
  let _ := Ueda.Normalization.reducedCurve_locallyPathConnectedSpace C (hs.reduced hc.isClosed)
  let _ := isConnected_iff_connectedSpace.mp hk
  let _ : PathConnectedSpace C := PathConnectedSpace.of_locallyPathConnectedSpace
  let _ := (Pic C).group
  change orderOf (normal hs hc) = _
  rw [normal_eq hs hc A ha]
  exact ((Pic C).flat_order Ueda.Normalization.compactReducedNormRigidity_proved
    (hs.reduced hc.isClosed) hc A.domain A.isOpen A.covers _).trans
    (Monodromy.order A.patches A.patches_open A.patches_cover A.normalCocycle x)

end System

variable {J : Type} {Ω : Set X} {A : System C J Ω}

include hs hc in
/-- IV.8.13(i) for a compact connected smooth curve in a surface,
with root-of-unity transitions and a map to the disc of exact multiplicity
as additional consequences. -/
theorem theorem_8_13_i (hk : _root_.IsConnected C) (ha : A.Order 1)
    (hi : A.Infinite) (x : C) (hf : Finite (A.monodromy x).range) :
    (A.Linearizes ∧ A.Foliates) ∧
    Main.HasFiniteRootUnityDefiningSystem (ℂ × ℂ) X C (Nat.card (A.monodromy x).range) ∧
    Nonempty (Main.DivisorDiscMap (ℂ × ℂ) X C (Nat.card (A.monodromy x).range)) := by
  rw [← ha.exponent_eq hs hc hk x]
  exact torsion_linearization hs hc hk (ha.unitary hs hc)
    ((ha.monodromy_iff hs hc hk x).mpr hf) ha hi

end
end ANNS.ChapterIV.SmoothCurve
