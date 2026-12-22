module

public import ANNS.ChapterIII.OhsawaOpenTestNorm
public import ANNS.ChapterIII.KazamaPluriForms

/-! # ANNS III.2.192. Scalar values and first derivatives of (0,0) tests in centered charts. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 795000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Ohsawa.Hartogs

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

open Serre
variable {Ω : Opens X}
local notation "𝒪ₚ" b:arg Ω:arg => Atlas.open_pure b Ω
local notation "∂₀" Ω:arg => frontier (Ω : Set X)
local notation "ℒΩ" => ScalarForms.line (A.openAtlas Ω)
local notation "g₀" => openMetric g Ω
local notation "h₀" => Ohsawa.flatLine (𝒪ₚ b Ω)

open Wirtinger
variable {f F : X → ℂ} {v : Tests (line A) 0 0}

abbrev Records (v : Tests ℒ 0 0) (f : X → ℂ) := Kazama.Potentials.Represents (testAsForm v) f


theorem scalar_evaluation (v : Tests ℒ p q) (x : X) (Z : Alg n)
    (eq : Bidegree.evaluate (Ohsawa.standard b x).domain (b.coord x x)
      (ScalarForms.Smooth.coeff (Ohsawa.standard b x) le_top (testAsForm v)) = Z) :
    ‖atFibre g 𝕙 p q x v‖ ^ 2 = (metricGram (g.val x) Z Z).re := by
  have hx := Metric.center_mem ℒ b x
  have he := scalar_point g (Ohsawa.standard b x) hx (testAsForm v) (testAsForm v)
  have hm : ((Ohsawa.standard b x).baseMetric g).m ((Ohsawa.standard b x).e x) =
      g.val x := center_base g ℒ x
  rw [atFibre_norm_sq]
  refine congrArg Complex.re (he.trans ?_)
  subst Z
  exact congrArg (fun M : Mat n => metricGram M _ _) hm

def firstColumn (f : H n → ℂ) (z : H n) : Alg n :=
  ∑ i, Db f z (OneOne.e i) • (basisGen .anti i * (1 : Alg n))


theorem recorded_partial (h : Records v f) (a : (ℒ).Display) (x : X)
    (hx : x ∈ a.base) (i : Fin a.dim) :
    (partialOp (direction a.domain) .anti i
      (Kazama.Potentials.readZero (testAsForm v) a le_top)).val (a.e x) =
      Db (f ∘ a.e.symm) (a.e x) (OneOne.e i) := by
  rw [partial_anti i _ (a.to_domain hx)]
  apply Levi.Db_congr
  filter_upwards [a.domain.isOpen.eventually_mem (a.to_domain hx)] with z hz
  exact Kazama.Potentials.Represents.read h a le_top hz

theorem first_read (h : Records v f) (a : (ℒ).Display) (x : X) (hx : x ∈ a.base) :
    Bidegree.evaluate a.domain (a.e x)
      (ScalarForms.Smooth.coeff a le_top (ScalarForms.Smooth.anti (testAsForm v))) =
      firstColumn (f ∘ a.e.symm) (a.e x) := by
  rw [ScalarForms.Smooth.coeff_anti,← Kazama.Potentials.read_column]
  simp only [Connection.scalar_eq,onForms,Bidegree.derivative,derive_simple,map_sum,evaluate_basic,
    recorded_partial h a x hx,firstColumn]

theorem recorded_norm (h : Records v f) (x : X) :
    ‖atFibre g 𝕙 0 0 x v‖ ^ 2 =
      (metricGram (g.val x) (unitForm n (f x)) (unitForm n (f x))).re := by
  apply scalar_evaluation g v x (unitForm n (f x))
  exact h (Ohsawa.standard b x) le_top x (Metric.center_mem ℒ b x)

variable [T2Space X]

theorem recorded_derivative (h : Records v f) (x : X) :
    ‖atFibre g 𝕙 0 1 x (testD ℒ 0 0 v)‖ ^ 2 =
      (metricGram (g.val x) (firstColumn (f ∘ (b.coord x).symm) (b.coord x x))
        (firstColumn (f ∘ (b.coord x).symm) (b.coord x x))).re := by
  apply scalar_evaluation g (testD ℒ 0 0 v) x (firstColumn (f ∘ (b.coord x).symm) (b.coord x x))
  exact first_read h (Ohsawa.standard b x) x (Metric.center_mem ℒ b x)

end ANNS.ChapterIII.Ohsawa.Hartogs





