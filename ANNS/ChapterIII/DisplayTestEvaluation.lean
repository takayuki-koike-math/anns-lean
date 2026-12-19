module

public import ANNS.ChapterIII.DisplayCurrentTransport

/-! # ANNS III.2.114. The dual change of frame on the overlap and its vanishing off the smaller display -/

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

theorem test_ext {η θ : Field (Test a.domain) a.dim}
    (he : ∀ x ∈ a.base,Bidegree.Frame.ev (a.e x) η = Bidegree.Frame.ev (a.e x) θ) : η = θ := by
  apply includeForm_injective
  apply Bidegree.evaluate_ext
  intro z hz
  rw [include_ev,include_ev]
  have hh := he _ (a.from_domain hz)
  rwa [a.e.right_inv hz.1] at hh

theorem send_eq (h : a.base ≤ b.base) (i j : Fin r)
    (η : Field (Test a.domain) a.dim) (hx : x ∈ a.base) :
    ev (b.e x) (a.send b h i j η) =
      a.coefficient b i j x • Bidegree.back (Jacobian.hol (b.coords a) (b.e x)) (ev (a.e x) η) := by
  have hz : b.e x ∈ (b.cut a.base).domain := (b.cut a.base).to_domain ⟨h hx,hx⟩
  rw [send,LinearMap.comp_apply,ev_push,LinearMap.comp_apply,← include_ev,
    pullTest_apply (a.overlap b h).symm _ hz,include_ev,ev_testField]
  have he : b.coords a (b.e x) = a.e x := by
    rw [coords,Function.comp_apply,b.e.left_inv (b.source (h hx))]
  rw [he,(a.entries_eq b h i j (a.to_domain hx)).eq_of_nhds,Function.comp_apply,
    a.e.left_inv (a.source hx),map_smul]

theorem send_out (h : a.base ≤ b.base) (i j : Fin r)
    (η : Field (Test a.domain) a.dim) (hb : x ∈ b.base) (hx : x ∉ a.base) :
    ev (b.e x) (a.send b h i j η) = 0 := by
  rw [send,LinearMap.comp_apply,ev_push,LinearMap.comp_apply]
  apply ev_zero
  intro he
  have hf : b.e.symm (b.e x) ∈ a.base := he.2.2
  rw [b.e.left_inv (b.source hb)] at hf
  exact hx hf

end Display

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
