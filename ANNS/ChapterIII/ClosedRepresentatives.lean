module

public import ANNS.ChapterIII.ClosedColumns
public import ANNS.ChapterIII.AnalyticColumns

/-! # ANNS III.2.17. One holomorphic local expression at each point suffices. -/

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

/-- Covariance on all overlaps is pointwise. Local holomorphy is only
requested in one chart and frame near each point. -/
structure ClosedValues (U : Opens X) (p : ℕ) (g : P.Values) : Prop where
  degree : ∀ (a : P.Display) (x : X), x ∈ a.base → x ∈ U → ∀ i, ofType p 0 (g a x i)
  transform : ∀ (a b : P.Display) (x : X), x ∈ a.base → x ∈ b.base → x ∈ U → ∀ i,
    g a x i = ∑ j, a.coefficient b i j x •
      Bidegree.back (Jacobian.hol (a.coords b) (a.e x)) (g b x j)
  regular : ∀ x ∈ U, ∃ b : P.Display, x ∈ b.base ∧ b.base ≤ U ∧
    ∀ y ∈ b.base, ∀ i, ∀ d : Bidegree.Alg b.dim →ₗ[ℂ] ℂ,
      A.Good (fun z ↦ d (g b z i)) y

namespace ClosedValues
variable {P} {g : P.Values} (h : P.ClosedValues U p g)

include h in
theorem represent (hu : x ∈ U) : ∃ b : P.Display, x ∈ b.base ∧ b.base ≤ U ∧
    ∃ v : Column b.domain r, WithFrame.component b.domain r .anti v = 0 ∧
      ∀ y ∈ b.base, ∀ i, b.atPoint y v i = g b y i := by
  obtain ⟨b,hx,hb,hg⟩ := h.regular x hu
  exact ⟨b,hx,hb,b.realize_good (g b) (fun y hy ↦ h.degree b y hy (hb hy)) hg⟩

include h in
theorem smooth : P.SmoothValues U p 0 g where
  degree := h.degree
  transform := h.transform
  smooth a i z hz hu := by
    obtain ⟨b,hb,hU,v,_,hv⟩ := h.represent hu
    let c := a.cut b.base
    have hz' : z ∈ c.domain := ⟨hz.1,a.from_domain hz,hb⟩
    refine ⟨c.domain,c.transform b (a.cut_in _) v i,hz',?_⟩
    filter_upwards [c.domain.isOpen.eventually_mem hz'] with y hy
    have hx := c.from_domain hy
    have he := c.at_transform b (a.cut_in _) v i hx
    rw [Display.atPoint,c.e.right_inv hy.1] at he
    refine (h.transform a b (a.e.symm y) hx.1 hx.2 (hU hx.2) i).trans (Eq.trans ?_ he.symm)
    rw [a.e.right_inv hy.1]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hv _ hx.2 j]; rfl

include h in
theorem closed {v : P.Form U p 0}
    (hv : ∀ (a : P.Display) y, y ∈ a.base → y ∈ U → ∀ i, Form.point v a y i = g a y i) :
    P.dbar U p 0 v = 0 := by
  apply Form.point_ext
  intro a x ha hu i
  obtain ⟨b,hb,hU,w,hw,he⟩ := h.represent hu
  have eq : v.val ⟨b,hU⟩ = w := b.ext fun y hy j ↦ by
    rw [← Form.point_eq v b hU hy,hv b y hy (hU hy),he y hy]
  have h0 : (P.dbar U p 0 v).val ⟨b,hU⟩ = 0 := by
    change WithFrame.component b.domain r .anti (v.val ⟨b,hU⟩) = 0
    rw [eq,hw]
  rw [Form.point_change _ a b ha hb hu i,Form.point_zero]
  exact Finset.sum_eq_zero fun j _ ↦ by
    rw [Form.point_eq _ b hU hb,h0,Display.atPoint,Pi.zero_apply,map_zero,map_zero,smul_zero]

include h in
theorem assemble : ∃ v : P.Form U p 0, P.dbar U p 0 v = 0 ∧
    ∀ (a : P.Display) y, y ∈ a.base → y ∈ U → ∀ i, Form.point v a y i = g a y i := by
  obtain ⟨v,hv,_⟩ := h.smooth.assemble
  exact ⟨v,h.closed hv,hv⟩

end ClosedValues

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
