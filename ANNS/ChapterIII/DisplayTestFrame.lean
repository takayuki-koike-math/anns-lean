module

public import ANNS.ChapterIII.ColumnCoordinates
public import ANNS.ChapterIII.L2ScalarAction

/-! # ANNS III.2.107. Compactly supported coordinate vectors in a display -/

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

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

variable (P) (U : Opens X)

variable {P U}
open MeasureTheory HodgeVolume
variable {K : Set X}

variable (h : P.Metric)

open scoped InnerProductSpace

namespace DisplayProbe

open TensorProduct


structure Cut (a : P.Inside ⊤) where
  val : X → ℝ
  smooth : P.SmoothOn ⊤ (fun y ↦ (val y : ℂ))
  compact : HasCompactSupport val
  within_base : tsupport val ⊆ a.val.base

variable {a : P.Inside ⊤}

namespace Cut

def toMultiplier (c : Cut a) : Multiplier P where
  val y := c.val y
  smooth := c.smooth
  compact := c.compact.comp_left (g := Complex.ofReal) Complex.ofReal_zero

def form (c : Cut a) (i : Slot a.val.dim r p q) : P.Form a.val.base p q :=
  let v : Column a.val.domain r := fun j ↦ c.smooth.read a ⊗ₜ[ℂ] unit i j
  have hv : TypedColumn p q v := fun j ↦ by
    unfold v unit
    rw [Pi.single_apply]
    split
    · exact pure_mem _ _ _
    · rw [tmul_zero]
      exact Submodule.zero_mem _
  ⟨(a.val.fromColumn v).val,(a.val.fromColumn v).property,fun b hb ↦
    b.transform_degree a.val hb hv⟩

theorem form_point (c : Cut a) (i : Slot a.val.dim r p q) (hy : x ∈ a.val.base) (j : Fin r) :
    Form.point (c.form i) a.val x j = (c.val x : ℂ) • unit i j := by
  rw [Form.point_eq _ _ le_rfl hy,form,Display.atPoint,a.val.fromColumn_apply,
    evaluate_basic,c.smooth.read_eq a (a.val.to_domain hy),a.val.e.left_inv (a.val.source hy)]

theorem exists_test (c : Cut a) (i : Slot a.val.dim r p q) :
    ∃ v : Tests P p q, Supported v.val (tsupport c.val) ∧
      ∀ z : a.val.domain, values v.val a z = (c.val (a.val.e.symm z) : ℂ) • unit i := by
  have hv (y) (hy : y ∈ a.val.base) (hn : y ∉ tsupport c.val) (j : Fin r) :
      Form.point (c.form i) a.val y j = 0 := by
    rw [c.form_point i hy, image_eq_zero_of_notMem_tsupport hn, Complex.ofReal_zero,zero_smul]
  obtain ⟨v,hv,he⟩ := extend_display a (c.form i) c.compact (isClosed_tsupport _) c.within_base hv
  exact ⟨v,hv,fun z ↦ funext fun j ↦ (he z j).trans (c.form_point i (a.val.from_domain z.property) j)⟩

def test (c : Cut a) (i : Slot a.val.dim r p q) := (c.exists_test i).choose

theorem test_supported (c : Cut a) (i : Slot a.val.dim r p q) :
    Supported (c.test i).val (tsupport c.val) :=
  (c.exists_test i).choose_spec.1

theorem test_values (c : Cut a) (i : Slot a.val.dim r p q) (z : a.val.domain) :
    values (c.test i).val a z = (c.val (a.val.e.symm z) : ℂ) • unit i :=
  (c.exists_test i).choose_spec.2 z

end Cut

structure Window (a : P.Inside ⊤) where
  small : Cut a
  big : Cut a
  plateau : ∀ x ∈ tsupport small.val, big.val =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ)

end DisplayProbe

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
