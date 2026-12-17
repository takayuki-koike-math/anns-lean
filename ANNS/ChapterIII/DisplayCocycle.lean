module

public import ANNS.ChapterIII.IntrinsicLeibniz
public import ANNS.ChapterIII.ExteriorReadChange

/-! # ANNS III.2.19. Cocycle and identity of the transition on all degrees. -/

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

open Bidegree.WithFrame.Connection

namespace Display

variable {P} (a b c : P.Display)

theorem coefficient_comp (hb : x ∈ b.base) (i j : Fin r) :
    a.coefficient c i j x =
      ∑ k, a.coefficient b i k x * b.coefficient c k j x :=
  a.coefficient_formula b hb _ _

theorem transform_self (v : Column a.domain r) : a.transform a le_rfl v = v := by
  apply a.ext
  intro x hx i
  rw [a.at_transform a _ _ _ hx]
  simp only [a.coords_self hx,back_one,coefficient,a.frame.read_write (a.valid hx)]
  simp [Pi.single_apply]

theorem transform_comp (hab : a.base ≤ b.base) (hbc : b.base ≤ c.base)
    (v : Column c.domain r) :
    a.transform b hab (b.transform c hbc v) = a.transform c (hab.trans hbc) v := by
  apply a.ext
  intro x hx i
  have hb := hab hx
  have e : Jacobian.hol (a.coords c) (a.e x) =
      Jacobian.hol (b.coords c) (b.e x) * Jacobian.hol (a.coords b) (a.e x) :=
    Tangent.jacobian_cocycle a.admitted b.admitted c.admitted (a.source hx) (b.source hb)
      (c.source (hbc hb))
  rw [a.at_transform b _ _ _ hx,a.at_transform c _ _ _ hx,e]
  simp only [b.at_transform c hbc v _ hb,map_sum,map_smul,back_mul,Finset.smul_sum,
    smul_smul,a.coefficient_comp b c hb,Finset.sum_smul]
  exact Finset.sum_comm

theorem transform_degree (h : a.base ≤ b.base) {v : Column b.domain r}
    (hv : TypedColumn p q v) : TypedColumn p q (a.transform b h v) := by
  rw [a.transition_eq b h]
  have ht : TypedColumn p q (pullC (a.substitution b h) r v) :=
    fun i ↦ (a.substitution b h).pullForm_type (hv i)
  have hd := (a.transition_degree b h).apply ht
  rwa [Nat.zero_add,Nat.zero_add] at hd

end Display

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
