module

public import ANNS.ChapterII.GeometricDescentComparison
public import ANNS.ChapterII.GeometricDescentSmooth

/-! # ANNS II.3.103. Realization by continuous and smooth complex bundles on the given base. -/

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

open CousinData.Vector (Model asOperator)
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [ChartedSpace H S]

instance memAtlas (A : Cocycle (space B) r) (i : A.I) :
    MemTrivializationAtlas ((core A).localTriv i) := by
  constructor
  exact ⟨i,rfl⟩

namespace Continuous
variable (A : Cocycle (space (Functions.continuous S)) r)

abbrev regular := continuousSections (Model r) (Fiber A)

def charts : Charts A (regular A) where
  e i := ofTrivialization ((core A).localTriv i) (ContinuousLinearEquiv.refl ℂ (Model r))
    (fun _ _ hx hf l ↦ (continuous_apply l).continuousAt.comp
      (continuous_read (e := (core A).localTriv i) hx hf))
    (fun v _ hx ↦ continuous_write (e := (core A).localTriv i) v hx)
  coord _ _ _ := rfl

variable {M : Modules.Mod (space (Functions.continuous S))} (b : Frames M r)

def iso : M ≅ (regular b.transition).sheaf := comparison b (charts b.transition)

theorem iso_read (i : b.I) (h : T ≤ b.U i) (a : sec M T) (x : T) :
    read b.transition i x.val ((regular b.transition).ev ((iso b).hom.val.app (op T) a) x) =
      atPoint (Functions.continuous S) x ∘ ((b.e i).coord h a) :=
  comparison_read b (charts b.transition) i h a x

def ofRank (h : Rank M r) :
    M ≅ (continuousSections (Model r) (Fiber (Frames.ofRank h).transition)).sheaf :=
  iso (Frames.ofRank h)

end Continuous

namespace Smooth
variable (A : Cocycle (space (smoothRing H S)) r)

abbrev regular := smoothSections (Model r) (Fiber A) H

def charts : Charts A (regular A) where
  e i := ofTrivialization ((core A).localTriv i) (ContinuousLinearEquiv.refl ℂ (Model r))
    (fun _ _ hx hf l ↦ contMDiffAt_pi_module_iff.mp
      (smooth_read (H := H) (e := (core A).localTriv i) hx hf) l)
    (fun v _ hx ↦ smooth_write (H := H) (e := (core A).localTriv i) v hx)
  coord _ _ _ := rfl

variable {M : Modules.Mod (space (smoothRing H S))} (b : Frames M r)

def iso : M ≅ (regular b.transition).sheaf := comparison b (charts b.transition)

theorem iso_read (i : b.I) (h : T ≤ b.U i) (a : sec M T) (x : T) :
    read b.transition i x.val ((regular b.transition).ev ((iso b).hom.val.app (op T) a) x) =
      atPoint (smoothRing H S) x ∘ ((b.e i).coord h a) :=
  comparison_read b (charts b.transition) i h a x

def ofRank (h : Rank M r) :
    M ≅ (smoothSections (Model r) (Fiber (Frames.ofRank h).transition) H).sheaf :=
  iso (Frames.ofRank h)

end Smooth

end ANNS.ChapterII.Ringed.GeometricDescent
