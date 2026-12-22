module

public import ANNS.ChapterIII.OhsawaSectionSize
public import ANNS.ChapterIII.DivisorManifoldChart

/-! # ANNS III.2.194. The effective Weil divisor and its actual canonical section. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3280000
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
open ComplexGeometry.AnalyticGeometry
open Cartier Cartier.Twist
variable [T2Space X] [SecondCountableTopology X]
variable {D : Weil.Divisor A.object} (hD : Weil.Effective D)

def outside (A : Atlas X) (D : Weil.Divisor A.object) : Opens X :=
  ⟨(Weil.support D)ᶜ,(Weil.support_closed D).isOpen_compl⟩

abbrev divisorLine (A : Atlas X)
    (D : Weil.Divisor A.object) := Cartier.Twist.bundle A (ofWeil A.manifold D)

include hD in
theorem effectiveCartier : Effective (ofWeil A.manifold D) :=
  (effective_compare _ _).mpr (by rw [toWeil_ofWeil];exact hD)

def divisorSection : Global (divisorLine A D) :=
  DivisorMetric.sectionD _ (effectiveCartier hD)

theorem divisor_zeros (x : X) :
    ev (divisorLine A D) x (divisorSection hD) = 0 ↔ x ∈ Weil.support D := by
  have e := DivisorMetric.support _ (effectiveCartier hD) x
  rw [toWeil_ofWeil] at e
  exact e

theorem divisor_nonzero (x : X) (hx : x ∈ outside A D) :
    ev (divisorLine A D) x (divisorSection hD) ≠ 0 :=
  mt (divisor_zeros hD x).mp hx

abbrev divisorFrame : (divisorLine A D).data.Frame (outside A D) :=
  sectionFrame (divisorSection hD) (divisor_nonzero hD)

theorem divisor_write (hx : x ∈ outside A D) :
    (divisorFrame hD).write x (Pi.single 0 1) =
      ev (divisorLine A D) x (divisorSection hD) :=
  section_write _ _ hx

theorem divisor_zero_size (h : (divisorLine A D).data.Metric)
    (x : X) (hx : x ∉ outside A D) :
    DivisorMetric.sizeSq (divisorSection hD) h x = 0 :=
  section_zero _ h ((divisor_zeros hD x).mpr (not_not.mp hx))

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {g : Fundamental.Metric b} (h : (divisorLine A D).data.Metric)

theorem divisor_approximation (Kah : g.Kahler)
    (a : ∀ x : X, x ∈ Weil.support D → (centralCurvature h b x).PosDef)
    (v : ScalarHol A (outside A D) n) (k : IsCompact K) (i : K ⊆ outside A D)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∃ w : (HolBundle.Line.power (divisorLine A D) j).data.Kernel ⊤ n,
      ∀ x ∈ K, density g (v - divide (divisorFrame hD) j w) x < ε :=
  uniform_approximation (divisorFrame hD) h Kah (section_size_smooth _ h)
    (fun x hx => section_size _ h (divisor_nonzero hD) x hx) (divisor_zero_size hD h)
    (fun x hx => a x (not_not.mp hx)) v k i he

end ANNS.ChapterIII.Ohsawa
