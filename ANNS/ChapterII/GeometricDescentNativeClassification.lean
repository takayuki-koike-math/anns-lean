module

public import ANNS.ChapterII.GeometricDescentNativeTransition

/-! # ANNS II.3.103. The classified bundle of the section sheaf has the original native atlas. -/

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

open CousinData.Vector (Model nativeAtlas unit_apply)
open scoped CousinData.Vector Bundle
open FiberBundle
variable {V : S → Type} [∀ x, AddCommGroup (V x)] [∀ x, TopologicalSpace (V x)]
    [∀ x, Module ℂ (V x)] [TopologicalSpace (TotalSpace (Model r) V)]
    [FiberBundle (Model r) V] [VectorBundle ℂ (Model r) V]


variable (r V)

def nativePresentation : CousinData.Presentation S (ComplexGL r) (Model r) where
  Index := S
  Total := TotalSpace (Model r) V
  projection := π (Model r) V
  atlas := nativeAtlas r V

def nativeClass : CousinData.Vector.Classes S r :=
  Quotient.mk (CousinData.isoSetoid S _ _) (nativePresentation r V)

namespace Continuous

def nativeCharts : NativeCharts (continuousSections (Model r) V) r where
  chart i := ofTrivialization (trivializationAt (Model r) V i) (ContinuousLinearEquiv.refl ℂ (Model r))
    (fun _ _ hx hf l ↦ (continuous_apply l).continuousAt.comp
      (continuous_read (e := trivializationAt (Model r) V i) hx hf))
    (fun v _ hx ↦ continuous_write (e := trivializationAt (Model r) V i) v hx)
  coord _ _ _ := rfl

theorem bundleEquiv_native :
    bundleEquiv S r (ofModule (nativeCharts r V).frames.rank) = nativeClass r V := by
  apply (CousinData.Vector.lemma_7_35 S r).injective
  rw [bundleEquiv_apply]
  exact Quotient.sound (related_continuous.mp ((nativeCharts r V).related (continuous_local S)))

end Continuous

namespace Smooth
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [ChartedSpace H S]
    [∀ x, Module ℝ (V x)] [VectorBundle ℝ (Model r) V]
    [ContMDiffVectorBundle ∞ (Model r) V 𝓘(ℝ,H)]

variable (H)

def nativeCharts : NativeCharts (smoothSections (Model r) V H) r where
  chart i := ofTrivialization (trivializationAt (Model r) V i) (ContinuousLinearEquiv.refl ℂ (Model r))
    (fun _ _ hx hf l ↦ contMDiffAt_pi_module_iff.mp
      (smooth_read (H := H) (e := trivializationAt (Model r) V i) hx hf) l)
    (fun v _ hx ↦ smooth_write (H := H) (e := trivializationAt (Model r) V i) v hx)
  coord _ _ _ := rfl

def nativeData : Presentations (smoothRing H S) r :=
  ⟨⟨S,NativeCharts.native (V := V)⟩,(nativeCharts r V H).actual_regular (smooth_local H S)⟩

theorem classification_native :
    classification H S r (ofModule (nativeCharts r V H).frames.rank) =
      regularClass (smooth_local H S) (nativeData r V H) := by
  unfold classification
  rw [modulesEquiv_apply]
  exact Quotient.sound ((nativeCharts r V H).related (smooth_local H S))

theorem underlying :
    toContinuous (smooth_local H S) r
      (classification H S r (ofModule (nativeCharts r V H).frames.rank)) =
        CousinData.Vector.lemma_7_35 S r (nativeClass r V) := by
  rw [classification_native,toContinuous_apply]
  rfl

end Smooth

end ANNS.ChapterII.Ringed.GeometricDescent
