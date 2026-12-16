module

public import ANNS.ChapterII.GeometricDescentCommon

/-! # ANNS II.3.103. Smooth fiberwise linear maps for sheaves of varying finite ranks. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.GeometricDescent

open Modules Descent Descent.Frame RankDescent BundleSections
open InternalHom (space)
open Filter Topology Matrix Bundle
open scoped Manifold ContDiff Classical
variable {S : TopCat.{0}} {B : Functions S} {U T D : Opens S} {r s : ℕ}

open CousinData.Vector (Model)
open FunctionRegularity.OpenRestriction
namespace Smooth
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [ChartedSpace H S]
variable {M N : Modules.Mod (space (smoothRing H S))}
    (h : FiniteLocallyFree M) (k : FiniteLocallyFree N)

abbrev Maps (b : Frames M r) (d : Frames N s) :=
  {q : ∀ x, Fiber b.transition x →L[ℂ] Fiber d.transition x //
    ContMDiff (𝓘(ℝ,H).prod 𝓘(ℝ,Model r)) (𝓘(ℝ,H).prod 𝓘(ℝ,Model s)) ∞ (Splitting.bundleMap (Model r) (Model s) q)}

def fromFrames (p : ℕ × ℕ) :
    Frames ((onOpen H (Locus.common h k p)).obj M) p.1 :=
  Locus.frames (C := smoothRing H (TopCat.of (Locus.common h k p)))
    (smooth_compatible (Locus.common h k p) 𝓘(ℝ,H)) h inf_le_left

def toFrames (p : ℕ × ℕ) :
    Frames ((onOpen H (Locus.common h k p)).obj N) p.2 :=
  Locus.frames (C := smoothRing H (TopCat.of (Locus.common h k p)))
    (smooth_compatible (Locus.common h k p) 𝓘(ℝ,H)) k inf_le_right

def varyingHom : (M ⟶ N) ≃ ∀ p, Maps (fromFrames h k p) (toFrames h k p) :=
  (Locus.morphisms h k (C := fun p ↦ smoothRing H (TopCat.of (Locus.common h k p)))
    (fun p ↦ smooth_compatible (Locus.common h k p) 𝓘(ℝ,H))).trans
      (Equiv.piCongrRight fun p ↦ homEquiv (fromFrames h k p) (toFrames h k p))

theorem varyingHom_apply (u : M ⟶ N) (p : ℕ × ℕ) :
    varyingHom h k u p = homEquiv (fromFrames h k p) (toFrames h k p)
      ((onOpen H (Locus.common h k p)).map u) := rfl

end Smooth

end ANNS.ChapterII.Ringed.GeometricDescent
