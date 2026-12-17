module

public import ANNS.ChapterIII.SliceDivision

/-! # ANNS Mini-Exercise III.2.8(i), Appendix p.898. Explicit common generators of the ideal sheaf -/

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

open Atlas Slice

variable {A : Atlas X} {B : Atlas Y} {S : Set X} {p q : S} {r s : ℕ}

open Coherence
open Oka.Transfer (rst)

theorem Slice.Frame.spans (a : Slice.Frame A p m r) : Spans (A.vanish S) a.generator := by
  apply (spans_iff_local _).mpr
  intro W w t x hx
  obtain ⟨T,j,ht,c,hc⟩ := a.expand w t hx
  refine ⟨T,j,j.trans w,ht,c,?_⟩
  apply Subtype.ext
  change (∑ i, c i • rst (A.vanish S) (j.trans w) (a.generator i)).val = _
  rw [Submodule.coe_sum]
  apply A.oka.ext
  intro y
  rw [map_sum]
  exact (hc y).symm

theorem Atlas.ideal_off {U : Opens X} (h : ∀ x ∈ U, x ∉ S) :
    (A.ideal S).obj (op U) = ⊤ :=
  eq_top_iff.mpr fun _ _ x hx ↦ (h _ x.property hx).elim

def Atlas.oneOff (A : Atlas X) {U : Opens X} (h : ∀ x ∈ U, x ∉ S) : Sec (A.vanish S) U :=
  ⟨(1 : A.Ring U),fun x hx ↦ (h _ x.property hx).elim⟩

theorem Atlas.spans_off {U : Opens X} (h : ∀ x ∈ U, x ∉ S) :
    Spans (A.vanish S) (fun _ : Fin 1 ↦ A.oneOff h) := by
  apply (spans_iff_local _).mpr
  intro W w t x hx
  refine ⟨W,le_rfl,w,hx,fun _ ↦ t.val,?_⟩
  rw [Finset.univ_unique,Finset.sum_singleton]
  apply Subtype.ext
  exact mul_one (show A.Ring W from t.val)

theorem IsSubmanifold.local_generators (h : IsSubmanifold A S) :
    LocallyFinitelyGenerated (A.vanish S) := by
  intro x
  by_cases hx : x ∈ S
  · let a := h.frame ⟨x,hx⟩
    exact ⟨a.domain,a.mem,_,a.generator,a.spans⟩
  · let U : Opens X := ⟨Sᶜ,h.closed.isOpen_compl⟩
    have hu : ∀ y ∈ U, y ∉ S := fun _ hy ↦ hy
    exact ⟨U,hx,1,_,Atlas.spans_off hu⟩

end ANNS.ChapterIII.ComplexGeometry
