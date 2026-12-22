module

public import ANNS.ChapterIII.DisplayTestEvaluation

/-! # ANNS III.2.114. Composition and restriction of test-form changes -/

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

open Plurisubharmonic.PotentialCurrent AnalyticGeometry.Integration.Restriction

namespace Display

variable (a b c : P.Display)

open Bidegree.Frame

theorem send_comp (hab : a.base ≤ b.base) (hbc : b.base ≤ c.base) (i k : Fin r)
    (η : Field (Test a.domain) a.dim) :
    ∑ j,b.send c hbc j k (a.send b hab i j η) = a.send c (hab.trans hbc) i k η := by
  apply c.test_ext
  intro x hc
  rw [map_sum]
  by_cases hx : x ∈ a.base
  · have hb := hab hx
    have e : Jacobian.hol (c.coords a) (c.e x) =
        Jacobian.hol (b.coords a) (b.e x) * Jacobian.hol (c.coords b) (c.e x) :=
      Tangent.jacobian_cocycle c.admitted b.admitted a.admitted (c.source hc) (b.source hb)
        (a.source hx)
    rw [a.send_eq c _ _ _ _ hx,e,← back_mul,a.coefficient_comp b c hb,Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro j _
    rw [b.send_eq c _ _ _ _ hb,a.send_eq b _ _ _ _ hx,map_smul,smul_smul,mul_comm]
  rw [a.send_out c _ _ _ _ hc hx]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hb : x ∈ b.base
  · rw [b.send_eq c _ _ _ _ hb,a.send_out b _ _ _ _ hb hx,map_zero,smul_zero]
  exact b.send_out c _ _ _ _ hc hb

theorem send_self (i j : Fin r) (η : Field (Test a.domain) a.dim) :
    a.send a le_rfl i j η = if i = j then η else 0 := by
  apply a.test_ext
  intro x hx
  rw [a.send_eq a _ _ _ _ hx,a.coords_self hx,back_one,coefficient,
    a.frame.read_write (a.valid hx)]
  by_cases he : i = j <;> simp [he]

theorem send_cut (T : Opens X) (i j : Fin r) (η : Field (Test (a.cut T).domain) a.dim) :
    (a.cut T).send a (a.cut_le T) i j η =
      if i = j then push (a.cut_domain_le T) η else 0 := by
  apply a.test_ext
  intro x hx
  by_cases he : x ∈ (a.cut T).base
  · rw [(a.cut T).send_eq a _ _ _ _ he]
    change a.coefficient a i j x • Bidegree.back (Jacobian.hol (a.coords a) (a.e x))
      (ev (a.e x) η) = _
    rw [a.coords_self hx,back_one,coefficient,a.frame.read_write (a.valid hx)]
    by_cases hj : i = j <;> simp [hj,ev_push]
  rw [(a.cut T).send_out a _ _ _ _ hx he]
  split
  · rw [ev_push]
    symm
    apply ev_zero
    intro hz
    have hf : a.e.symm (a.e x) ∈ (a.cut T).base := hz.2
    rw [a.e.left_inv (a.source hx)] at hf
    exact he hf
  rw [map_zero]

end Display

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
