module

public import ANNS.ChapterIII.OhsawaCutError

/-! # ANNS III.2.194. The support of the Dolbeault error is contained in the band. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2290000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Ohsawa

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5500
open ComplexTangent ComplexGeometry Filter Set Function
open scoped Topology ContDiff Manifold ComplexOrder ComplexConjugate
open HolBundle HolBundle.Presentation Bidegree Bidegree.WithFrame
open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped TensorProduct Bundle InnerProductSpace LinearPMap
open Hodge MeasureTheory HodgeVolume GraphCore L2Existence
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {x y : X} {n p q r : ℕ}
open KodairaEmbedding Plurisubharmonic Plurisubharmonic.Strict
variable {b : A.Pure n} {ψ : X → ℝ} {c : ℝ} {K : Set X} {W U : Opens X}
variable {L N R : HolBundle.Object A 1} (F : L.data.Frame U) (G : N.data.Frame U)
variable {s : X → ℝ} {t : ℝ} (d : A.RealCOn ∞ s univ) (z : ∀ x ∉ U, s x = 0) (ht : 0 < t)

variable [CompactSpace X]

theorem error_inner (v : L.data.Kernel U p) (l : W ≤ U) (e : ∀ x ∈ W, 2*t ≤ s x) :
    onOpen W (testAsForm (error d z ht v)) = 0 := by
  change L.data.dbar W p 0 (onOpen W (truncate d z ht v.val)) = 0
  rw [truncate_one d z ht _ l e]
  change L.data.restrictForm p 1 l (L.data.dbar U p 0 v.val) = 0
  rw [show L.data.dbar U p 0 v.val = 0 from v.property,map_zero]

theorem error_outer (v : L.data.Kernel U p) (e : ∀ x ∈ W, s x ≤ t) :
    onOpen W (testAsForm (error d z ht v)) = 0 := by
  change L.data.dbar W p 0 (onOpen W (truncate d z ht v.val)) = 0
  rw [truncate_zero d z ht _ e,map_zero]

theorem error_support (v : L.data.Kernel U p) : support (error d z ht v) ⊆ band s t := by
  have ds : Continuous s := continuous_iff_continuousAt.mpr fun x => (d x trivial).continuousAt
  apply support_min _ _ (isClosed_Icc.preimage ds)
  intro a w hw
  let y := a.val.e.symm w
  by_cases h : s y < t
  · let V : Opens X := ⟨{x | s x < t}, isOpen_lt ds continuous_const⟩
    have e := error_outer d z ht v (W:=V) fun _ h => le_of_lt h
    exact values_zero_on _ e a w h
  have h' : 2*t < s y := lt_of_not_ge fun r => hw ⟨le_of_not_gt h,r⟩
  let V : Opens X := ⟨{x | 2*t < s x}, isOpen_lt continuous_const ds⟩
  have l : V ≤ U := by
    intro x hx
    by_contra i
    exact ((show 0 < 2*t by positivity).trans hx).ne' (z x i)
  have e := error_inner d z ht v l fun _ h => le_of_lt h
  exact values_zero_on _ e a w h'

end ANNS.ChapterIII.Ohsawa
