module

public import ANNS.ChapterIII.NemirovskiObstruction
public import ANNS.ChapterIII.SerreMetricExistence
public import ANNS.ChapterIII.TrivialPresentation

/-! # ANNS III.2.191. The obstruction on an arbitrary complex surface without metric or integration inputs. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2620000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Nemirovski

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5300
open ComplexTangent ComplexGeometry Filter Set Function
open scoped Topology ContDiff Manifold Bundle
open HolBundle HolBundle.Presentation Bidegree Bidegree.WithFrame
open Bidegree.WithFrame.Connection OneOne Levi
open scoped ComplexOrder ComplexConjugate TensorProduct
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {x y : X} {r n : ℕ}
variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (_root_.Bundle.TotalSpace (H r) V)]
variable (P : Presentation A V r) {b : A.Pure 2} (g : Fundamental.Metric b)
variable {ψ : X → ℝ} {c : OpenPartialHomeomorph X (H n)} {z : H n}
variable {K : Set X} {a : ℝ}
open Hodge MeasureTheory HodgeVolume
variable (h : SmoothReal A ψ)
variable {e : OpenPartialHomeomorph X (H 2)} {w : H 2}
variable (he : A.Admits ⟨2,e⟩) (hw : w ∈ e.target)
open Plurisubharmonic.Strict

variable [T2Space X] [SecondCountableTopology X]

theorem no_strict (b : A.Pure 2) (h : SmoothReal A ψ) (d : FlatZero A ψ)
    (k : IsCompact (slab ψ a)) (ne : (strip ψ a).Nonempty) {f : X → ℝ}
    (c : ContinuousOn f (strip ψ a)) (p : ∀ x ∈ strip ψ a, InteriorTest A ψ f x) : False := by
  let _ := A.locallyCompact
  exact obstruction (ProductBundle.bundle A 1) (Tangent.Hermitian.choose b) h d k p ne c

end ANNS.ChapterIII.Nemirovski
