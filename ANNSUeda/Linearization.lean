module

public import ANNSUeda.TorsionFormal
public import ANNSUeda.ArithmeticFormal

/-! # ANNS IV.8.13. Linearization with a prescribed first jet for smooth compact curves. -/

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

/-- The extension need never be supplied by the caller. -/
theorem extension_exists (hu : Unitary hs hc) :
    Nonempty (Ordinary.ExtensionOf (Pic C) (normal hs hc)) :=
  Ueda.Manuscript.exists_normal_extension C (hs.reduced hc.isClosed) hc
    (Background.surfaceFlatNeighborhoodExtension X) (surfaceCartanCore_from_anns X).cartier
    (surfaceCartanCore_from_anns X).reduced (Pic C) (presentation hs hc) hu

variable {J : Type} {Ω : Set X} {A : System C J Ω}

/-- IV.8.13(i), assuming torsion in the ordinary Picard group. Includes
the exact multiplicity and the linearization respecting the fixed first jet. -/
theorem torsion_linearization (hk : _root_.IsConnected C) (hu : Unitary hs hc)
    (ht : Torsion hs hc) (ha : A.Order 1) (hi : A.Infinite) :
    (A.Linearizes ∧ A.Foliates) ∧
    Main.HasFiniteRootUnityDefiningSystem (ℂ × ℂ) X C (exponent hs hc) ∧
    Nonempty (Main.DivisorDiscMap (ℂ × ℂ) X C (exponent hs hc)) := by
  obtain ⟨L⟩ := extension_exists hs hc hu
  have h := Ueda.Manuscript.theorem_1_1_normalization_foundations_arbitrary_from_anns C
    (hs.reduced hc.isClosed) hc hk _ (presentation hs hc) hu ht L
  have hf := torsion_formal hs hc hk hu ht hi.infiniteType L
  have r := (System.linearizes_iff hs hc ha).mpr (h.2.2.mp hf)
  exact ⟨⟨r,r.foliates hs hc hk⟩,h.1.mp hf,h.2.1.mp hf⟩

/-- IV.8.13(ii) in rank one for the identity covering with its
Euclidean Picard metric. No formal identification is an input. -/
theorem arithmetic_linearization (hk : _root_.IsConnected C) (hu : Unitary hs hc)
    (d : Ordinary.EuclideanPicardMetric (Pic C)) (hd : Arithmetic hs hc hu d)
    (ha : A.Order 1) (hi : A.Infinite) : A.Linearizes ∧ A.Foliates := by
  obtain ⟨L⟩ := extension_exists hs hc hu
  have h := Ueda.Manuscript.theorem_1_2_riemann_arbitrary_from_anns C
    (hs.reduced hc.isClosed) hc _ (presentation hs hc) hu d hd hk (hs.irreducible hc.isClosed) L
  have hf := arithmetic_formal hs hc hk hu d hd hi.infiniteType L
  have r := (System.linearizes_iff hs hc ha).mpr (h.mp hf)
  exact ⟨r,r.foliates hs hc hk⟩

end
end ANNS.ChapterIV.SmoothCurve
