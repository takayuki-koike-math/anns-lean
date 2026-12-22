module

public import ANNS.ChapterIII.OhsawaShell

/-! # ANNS III.2.194. The closed error term and its behavior under bundle maps. -/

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

def asTest (v : L.data.Form ⊤ p q) : Tests L.data p q :=
  ⟨L.data.asMixed ⊤ p q v, v.property.2,univ,isCompact_univ,fun _ _ h => (h trivial).elim⟩

theorem asTest_form (v : L.data.Form ⊤ p q) : testAsForm (asTest v) = v := rfl

variable [T2Space X]

theorem asTest_dbar (v : L.data.Form ⊤ p q) :
    testD L.data p q (asTest v) = asTest (L.data.dbar ⊤ p q v) := rfl

def error (v : L.data.Kernel U p) : Tests L.data p 1 :=
  asTest (L.data.dbar ⊤ p 0 (truncate d z ht v.val))

theorem error_closed (v : L.data.Kernel U p) : testD L.data p 1 (error d z ht v) = 0 := by
  rw [error,asTest_dbar,L.data.dbar_square]
  rfl

omit [T2Space X] in
theorem error_convert (v : L.data.Kernel U p) :
    onOpen U (testAsForm (error d z ht (holomorphic F G v))) =
      convertForm F G (onOpen U (testAsForm (error d z ht v))) :=
  truncate_dbar F G d z ht v.val

omit [T2Space X] in
theorem values_zero_on (u : L.data.Form ⊤ p q) (hu : onOpen W u = 0)
    (a : L.data.Inside ⊤) (w : a.val.domain) (hw : a.val.e.symm w ∈ W) :
    values (asTest u).val a w = 0 := by
  funext i
  have h := Form.point_restrict u a.val (show W ≤ ⊤ from le_top)
    (a.val.from_domain w.property) hw i
  change L.data.restrictForm p q (show W ≤ ⊤ from le_top) u = 0 at hu
  rw [hu,Form.point_zero,Form.point_eq u a.val a.property (a.val.from_domain w.property),
    Display.atPoint,a.val.e.right_inv w.property.1] at h
  exact h.symm

end ANNS.ChapterIII.Ohsawa

