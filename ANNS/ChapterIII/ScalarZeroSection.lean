module

public import ANNS.ChapterIII.ScalarChernDifferential
public import ANNS.ChapterIII.SmoothFunctionAction
public import ANNS.ChapterIII.LocalZeroColumn

/-! # ANNS III.2.125. Recovering a globally defined function from the scalar (0,0)-form -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}


open LocalDolbeault
variable {P}
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4096

open ANNS.ChapterII.LocalDeRham ANNS.ChapterII.SheafModules
open ANNS (LinearOpenPresheaf)
set_option maxHeartbeats 2100000

namespace Dolbeault
variable (P)

open ANNS.NonnegativeCohomology

namespace ScalarForms

namespace Smooth

variable {b : A.Pure n} (g : Fundamental.Metric b)
set_option maxRecDepth 6800
open Bidegree.WithFrame.Connection


open scoped ComplexConjugate
variable (v : Sections A ⊤ 0 0)

def coefficientFunction (a : (line A).Display) : Scalar a.domain :=
  (zero_form.mp (typed a le_top v)).choose

theorem function_column (a : (line A).Display) :
    Connection.scalar a.domain (coefficientFunction v a) = coeff a le_top v :=
  (zero_form.mp (typed a le_top v)).choose_spec

theorem function_change (a c : (line A).Display) (h : a.base ≤ c.base) :
    coefficientFunction v a = (a.substitution c h).scalarMap (coefficientFunction v c) := by
  have he := congrFun (Form.change v (standard a) (standard c) le_top le_top h) 0
  rw [standard_form a c] at he
  apply Connection.scalar_inj
  rw [function_column,← pull_scalar,function_column]
  exact he

theorem function_agrees (a c : (line A).Display) (h : a.base ≤ c.base) (hx : x ∈ a.base) :
    (coefficientFunction v a).val (a.e x) = (coefficientFunction v c).val (c.e x) := by
  rw [function_change v a c h,(a.substitution c h).scalarMap_apply _ (a.to_domain hx)]
  exact congrArg (fun y ↦ (coefficientFunction v c).val (c.e y)) (a.e.left_inv (a.source hx))

def valueFunction (x : X) : ℂ :=
  let a := ((line A).displays_cover x).choose
  (coefficientFunction v a).val (a.e x)

theorem value_chart (a : (line A).Display) (hx : x ∈ a.base) :
    valueFunction v x = (coefficientFunction v a).val (a.e x) := by
  let c := ((line A).displays_cover x).choose
  have hc : x ∈ c.base := ((line A).displays_cover x).choose_spec
  let d := a.cut c.base
  have hd : x ∈ d.base := ⟨hx,hc⟩
  exact (function_agrees v d c (a.cut_in c.base) hd).symm.trans
    (function_agrees v d a (a.cut_le c.base) hd)

theorem value_coordinates (a : (line A).Display) {z : H a.dim} (hz : z ∈ a.domain) :
    valueFunction v (a.e.symm z) = (coefficientFunction v a).val z := by
  rw [value_chart v a (a.from_domain hz),a.e.right_inv hz.1]

theorem value_smooth : (line A).SmoothOn ⊤ (valueFunction v) :=
  fun a ↦ (coefficientFunction v a.val).property.1.congr
    (fun _ hz ↦ value_coordinates v a.val hz)

theorem real_value (hr : bar v = v) (x : X) :
    ((valueFunction v x).re : ℂ) = valueFunction v x := by
  obtain ⟨a,ha⟩ := (line A).displays_cover x
  have h : barScalar a.domain (coefficientFunction v a) = coefficientFunction v a := by
    apply Connection.scalar_inj
    rw [← cbar_scalar,function_column]
    exact (coeff_bar a le_top v).symm.trans (congrArg (coeff a le_top) hr)
  have e : conj (valueFunction v x) = valueFunction v x := by
    rw [value_chart v a ha]
    exact congrArg (fun f : Scalar a.domain ↦ f.val (a.e x)) h
  exact Complex.conj_eq_iff_re.mp e

end Smooth

end ScalarForms

end Dolbeault

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
