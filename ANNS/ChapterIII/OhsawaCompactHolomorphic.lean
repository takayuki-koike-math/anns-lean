module

public import ANNS.ChapterIII.OhsawaComplement
public import ANNS.ChapterIII.CompletePshMetric

/-! # ANNS III.2.196. Vanishing of compactly supported holomorphic forms. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2670000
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
variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (_root_.Bundle.TotalSpace (H 1) V)] {P : Presentation A V 1}
variable {b : A.Pure n} (g : Fundamental.Metric b) {h k : P.Metric}
variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]
variable {M c : ℝ}
variable {χ : X → ℝ}
local notation "L₀" => ProductBundle.bundle A 1
open Atlas Atlas.Pure

open Dolbeault
local notation "ℒ" => ScalarForms.line A
local notation "𝕙" => Ohsawa.flatLine b
open scoped Matrix
variable {K : Set X} {i j l : ℕ}
open ScalarForms (line)
open ScalarForms.Smooth (Sections coeff coeff_bar coeff_ext bar standard_metric)


open ANNS.ChapterIII.Ohsawa.Hartogs
open Fundamental.Metric (PshExhaustion)
open ANNS.NonnegativeCohomology

variable [PreconnectedSpace X] [NoncompactSpace X]

theorem compact_closed_zero (h : P.Metric) (a : g.Complete)
    (v : Tests P p 0) (d : testD P p 0 v = 0) : v = 0 := by
  have k := smooth_in_domain g h v
  rw [d,map_zero] at k
  obtain ⟨K,c,s⟩ := test_compact v
  let W : Opens X := ⟨Kᶜ,c.isClosed.isOpen_compl⟩
  have hw : (W : Set X).Nonempty := by
    apply nonempty_compl.mpr
    intro e
    rw [e] at c
    exact NoncompactSpace.noncompact_univ c
  apply embed_injective g h p 0
  rw [map_zero]
  apply weak_identity g a k hw
  filter_upwards [sectionOf_test g h v] with x hx h'
  exact hx.trans (Nadel.atFibre_off g h s h')

theorem compact_holomorphic_zero (a : g.Complete) (p : ℕ) :
    Subsingleton (Dolc ℒ b p 0) := by
  let e := zeroEquiv (dc ℒ b p) (dc_square ℒ b p)
  have z (v : cycles (dc ℒ b p) 0) : v = 0 := by
    have hv : (ℒ).dbar ⊤ p 0 v.val.val = 0 :=
      congrArg Subtype.val (show dc ℒ b p 0 v.val = 0 from v.property)
    have y := compact_closed_zero g 𝕙 a _ (asTest_closed v.val.val v.val.property hv)
    apply Subtype.ext
    apply Subtype.ext
    exact Subtype.ext (congrArg (fun t : Tests ℒ p 0 => t.val.val) y)
  exact ⟨fun u v => e.injective ((z _).trans (z _).symm)⟩

end ANNS.ChapterIII.Ohsawa
