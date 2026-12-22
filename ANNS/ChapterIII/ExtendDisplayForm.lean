module

public import ANNS.ChapterIII.SmoothDolbeaultTests
public import ANNS.ChapterIII.FormGluing

/-! # ANNS III.2.107. Extension of a form supported in the interior of a display -/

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

variable (a : P.Inside ⊤) (u : P.Form a.val.base p q)

def zeroValues : P.Values := fun c y i ↦
  if y ∈ a.val.base then Form.point u c y i else 0

theorem zeroValues_smooth (hk : IsClosed K) (ha : K ⊆ a.val.base)
    (hu : ∀ y ∈ a.val.base, y ∉ K → ∀ i, Form.point u a.val y i = 0) :
    P.SmoothValues ⊤ p q (zeroValues a u) where
  degree c y hy _ i := by
    unfold zeroValues
    split
    · exact Form.point_degree _ _ hy ‹_› _
    · simp [ofType]
  transform c d y hc hd _ i := by
    by_cases hy : y ∈ a.val.base
    · simpa only [zeroValues,ite_eq_left hy] using Form.point_change u c d hc hd hy i
    · simp [zeroValues,hy]
  smooth c i z hz _ := by
    by_cases hy : c.e.symm z ∈ a.val.base
    · have ht : z ∈ (c.cut a.val.base).domain := ⟨hz.1,c.from_domain hz,hy⟩
      refine ⟨_,u.val ⟨c.cut a.val.base,c.cut_in _⟩ i,ht,?_⟩
      filter_upwards [(c.cut a.val.base).domain.isOpen.eventually_mem ht] with w hw
      exact (ite_eq_left ((c.cut a.val.base).from_domain hw).2).trans
        (Form.point_column u c i hw)
    · have he : c.e.symm z ∈ Kᶜ := fun h ↦ hy (ha h)
      refine ⟨c.domain,0,hz,?_⟩
      filter_upwards [c.domain.isOpen.eventually_mem hz,
        (c.e.symm.continuousAt hz.1).eventually (hk.isOpen_compl.eventually_mem he)] with w hw hn
      rw [map_zero,zeroValues]
      split
      · rename_i ht
        rw [Form.point_change _ c a.val (c.from_domain hw) ht ht i]
        exact Finset.sum_eq_zero fun j _ ↦ by rw [hu _ ht hn j,map_zero,smul_zero]
      · rfl

theorem extend_display (hk : IsCompact K) (hcl : IsClosed K) (ha : K ⊆ a.val.base)
    (hu : ∀ y ∈ a.val.base, y ∉ K → ∀ i, Form.point u a.val y i = 0) :
    ∃ v : Tests P p q, Supported v.val K ∧
      ∀ z : a.val.domain, ∀ i, values v.val a z i = Form.point u a.val (a.val.e.symm z) i := by
  obtain ⟨v,hv,_⟩ := (zeroValues_smooth a u hcl ha hu).assemble
  let w : P.MixedForm ⊤ := ⟨v.val,v.property.1⟩
  have eq (c : P.Inside ⊤) (z : c.val.domain) (i : Fin r) :
      values w c z i = zeroValues a u c.val (c.val.e.symm z) i := by
    rw [← hv _ _ (c.val.from_domain z.property) trivial,Form.point_eq _ _ c.property
      (c.val.from_domain z.property),Display.atPoint,c.val.e.right_inv z.property.1]
    rfl
  have hs : Supported w K := by
    intro c z hn
    funext i
    rw [eq,zeroValues,Pi.zero_apply]
    split
    · rename_i ht
      rw [Form.point_change _ c.val a.val (c.val.from_domain z.property) ht ht i]
      exact Finset.sum_eq_zero fun j _ ↦ by rw [hu _ ht hn j,map_zero,smul_zero]
    · rfl
  exact ⟨⟨w,v.property.2,K,hk,hs⟩,hs,fun z i ↦ (eq a z i).trans
    (ite_eq_left (a.val.from_domain z.property))⟩

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
