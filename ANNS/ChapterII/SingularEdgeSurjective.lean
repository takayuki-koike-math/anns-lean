module

public import ANNS.ChapterII.SingularEdgeEliminate

/-! # ANNS II.3.81. Every ordinary class comes from a Čech representative after refinement. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.TopologicalComparison.SingularEdge

universe u

open scoped Simplicial
open Integral.CechSimplicial Integral.FirstQuadrant
open Comparison
attribute [local instance] OrderedCech.has_ext
variable {X Y Z : TopCat.{u}} {ι κ τ : Type u}
    {U : ι → Opens X} {V : κ → Opens Y} {W : τ → Opens Z}
    {G F : Type u} [AddCommGroup G] [AddCommGroup F] {m n p q : ℕ}

open SmallSingular
open scoped Topology
open Integral.FirstQuadrant.Diagram

theorem axis_lift [LocallyPathConnectedSpace X] (x : AT U G)
    (hx : x ∈ (K U G).total.space m) (ha : OnAxis x) (hd : OnAxis ((K U G).d x)) :
    ∃ a : A (GX X G) U m, axis U G m a = x := by
  let e : (K U G).edge.space m := ⟨x,hx,ha,(K U G).vertical_zero_of_axis ha hd⟩
  obtain ⟨a,h⟩ := embed_surj (x m 0) (vertical_zero _ ((K U G).edge_value_closed m e))
  refine ⟨a,?_⟩
  change single (Terms (patches U) G) m 0 (embed U G m a) = x
  rw [h]
  exact (K U G).edge_single_value m e

theorem axis_is_closed (a : A (GX X G) U m) (h : (K U G).d (axis U G m a) = 0) :
    d (GX X G) U m a = 0 := by
  apply axis_injective
  rw [← axis_d,h,map_zero]

variable [T2Space X] [ParacompactSpace X] (h : LocallyContractibleSpace X)

include h in
theorem refined_rep (hu : iSup U = ⊤) (x : TC (patches U) G m) :
    ∃ (κ : Type u) (V : κ → Opens X) (_ : iSup V = ⊤) (r : Refinement U V)
      (a : A (GX X G) V m) (ha : d (GX X G) V m a = 0),
      (rho r G).totalMap m (cls (patches U) G m x) = entry a ha := by
  have : LocallyPathConnectedSpace X := locally_path_connected h
  have hd : (K U G).d x.val = 0 := x.property.2
  obtain ⟨κ,V,hv,r,t,ht,hb⟩ := normalize h hu x.val x.property.1
    (by rw [hd]; exact fun _ _ ↦ rfl)
  let y := (rho r G).ambient x.val - (K V G).d t
  have hy : y ∈ (K V G).total.space m :=
    Submodule.sub_mem _ ((rho r G).ambient_total _ _ x.property.1) (lower_diagonal ht)
  have hdy : (K V G).d y = 0 := by
    unfold y
    rw [map_sub,(K V G).d_square,sub_zero,(rho r G).ambient_d,hd,map_zero]
  obtain ⟨a,he⟩ := axis_lift y hy hb (by rw [hdy]; exact fun _ _ ↦ rfl)
  refine ⟨κ,V,hv,r,a,axis_is_closed a (by rw [he,hdy]),?_⟩
  apply (Submodule.Quotient.eq _).mpr
  refine ⟨⟨t,ht⟩,Subtype.ext ?_⟩
  change (K V G).d t = (rho r G).ambient x.val - axis V G m a
  rw [he]
  unfold y
  rw [sub_sub_cancel]

include h in
theorem representative_after_refinement (hu : iSup U = ⊤)
    (z : AlgebraicTopology.SingularCohomology X G m) :
    ∃ (κ : Type u) (V : κ → Opens X) (hv : iSup V = ⊤) (_ : Refinement U V)
      (a : A (GX X G) V m) (ha : d (GX X G) V m a = 0),
      toSingular hv G m (cl a ha) = z := by
  obtain ⟨x,hx⟩ := Submodule.Quotient.mk_surjective _ (toTotal hu G m z)
  obtain ⟨κ,V,hv,r,a,ha,he⟩ := refined_rep h hu (m := m) x
  refine ⟨κ,V,hv,r,a,ha,?_⟩
  apply (toTotal hv G m).injective
  rw [toTotal_toSingular,fromCover_cl,← he,
    show cls (patches U) G m x = toTotal hu G m z from hx]
  exact (total_natural (refinement r) hu hv z).trans (congrArg (toTotal hv G m) (ordinaryPull_id z))

include h in
theorem comparison_surjective (G : Type u) [AddCommGroup G] (m : ℕ) :
    Function.Surjective (comparison X G m) := by
  intro z
  let U : PUnit.{u+1} → Opens X := fun _ ↦ ⊤
  have hu : iSup U = ⊤ := iSup_const
  obtain ⟨κ,V,hv,_,a,ha,e⟩ := representative_after_refinement h hu z
  exact ⟨leg (GX X G).obj m hv (cl a ha),(comparison_leg hv (cl a ha)).trans e⟩

end ANNS.ChapterII.OrderedCech.TopologicalComparison.SingularEdge
