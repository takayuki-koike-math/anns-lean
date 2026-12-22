module

public import ANNS.ChapterIII.OhsawaDualInequality
public import ANNS.ChapterIII.ScalarChernDifferential
public import ANNS.ChapterIII.SerreStarSwap

/-! # ANNS III.2.192. Identifying the flat unit metric with the scalar Chern metric. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2700000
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

omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X] in
theorem scalar_length (b : A.Pure n) (x : X) :
    (ScalarForms.Smooth.flatLine A).metric.lengthSq (Ohsawa.standard b x) x = 1 := by
  let a := Ohsawa.standard b x
  let z : (ScalarForms.standard a).domain := ⟨a.e x,a.to_domain (Metric.center_mem L₀ b x)⟩
  have he := (ScalarForms.Smooth.flatLine A).metric.M_value (ScalarForms.standard a) z 0 0
  rw [standard_metric,map_one,Matrix.one_apply_eq] at he
  have hz : (ScalarForms.standard a).e.symm z = x :=
    a.e.left_inv (a.source (Metric.center_mem L₀ b x))
  have hb : (ScalarForms.standard a).basisVector x 0 = a.basisVector x 0 := by
    change ((L₀).localFrame ()).write x (Pi.single 0 1) =
      ((L₀).localFrame ((L₀).cover x).choose).write x (Pi.single 0 1)
    rw [show ((L₀).cover x).choose = () from Subsingleton.elim (α:=Unit) _ _]
  rw [hz,hb] at he
  apply Complex.ofReal_injective
  rw [Metric.lengthSq_coe,Complex.ofReal_one]
  exact he.symm

omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X] in
theorem scalar_flat (b : A.Pure n) :
    Ohsawa.flatLine b = (ScalarForms.Smooth.flatLine A).metric := by
  have e : (Ohsawa.flatLine b).form = (ScalarForms.Smooth.flatLine A).metric.form := by
    funext x
    apply LinearMap.ext
    intro u
    apply LinearMap.ext
    intro v
    have hx := Metric.center_mem L₀ b x
    rw [Metric.pair_line _ (Ohsawa.standard b x) hx,
      Metric.pair_line (ScalarForms.Smooth.flatLine A).metric (Ohsawa.standard b x) hx,
      flat_length b x hx,scalar_length]
  suffices ∀ h k : (L₀).Metric, h.form = k.form → h = k from this _ _ e
  rintro ⟨a,_⟩ ⟨c,_⟩ h
  cases h
  rfl

end ANNS.ChapterIII.Ohsawa.Hartogs

