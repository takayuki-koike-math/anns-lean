module

public import ANNS.ChapterII.SingularEdgeLocal
public import ANNS.ChapterII.ParacompactRefinement

/-! # ANNS II.3.81. Killing a whole positive row of a total cocycle by a single refinement. -/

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

theorem vertical_zero (c : Cochain (patches U) G q p)
    (hc : (K U G).vertical p q c = 0) : differential (patches U) G q p c = 0 := by
  change (-1 : ℤ)^p • differential (patches U) G q p c = 0 at hc
  have he := congrArg (fun w : Cochain (patches U) G (q+1) p ↦ (-1 : ℤ)^p • w) hc
  simpa only [smul_smul,← mul_pow,neg_mul_neg,one_mul,one_pow,one_smul,smul_zero] using he

variable [T2Space X] [ParacompactSpace X] (h : LocallyContractibleSpace X)

include h in
theorem refined_primitive (hu : iSup U = ⊤)
    (a : Cochain (patches U) G (q+1) p) (ha : (K U G).vertical p (q+1) a = 0) :
    ∃ (V : X → Opens X) (_ : iSup V = ⊤) (r : Refinement U V)
      (b : Cochain (patches V) G q p),
      (K V G).vertical p q b = (refinement r).component G (q+1) p a := by
  have hloc (t : Fin (p+1) → ι) (x : X) (hx : x ∈ meet U t) :
      ∃ (S : Set X) (i : S ⊆ meet U t), x ∈ interior S ∧
        (ContinuousMap.inclusion i).Nullhomotopic := by
    obtain ⟨S,i,hs,he⟩ := h x _ ((meet U t).isOpen.mem_nhds hx)
    exact ⟨S,i,mem_interior_iff_mem_nhds.mpr hs,he⟩
  choose S i hs he using hloc
  let D (t : Fin (p+1) → ι) (x : X) (hx : x ∈ meet U t) : Opens X :=
    ⟨interior (S t x hx),isOpen_interior⟩
  obtain ⟨V,hv,r,hsim⟩ := simultaneous_refinement hu D hs
  let c := (refinement r).component G (q+1) p a
  have hb (t : Fin (p+1) → X) :
      ∃ b, Integral.SimplicialCochains.differential (piece V t) G q b = c t := by
    by_cases ht : (meet V t : Set X).Nonempty
    · obtain ⟨hx,ho⟩ := hsim t ht
      exact component_primitive r t (Set.Subset.trans ho interior_subset)
        (i (r.index ∘ t) (t 0) hx) (he (r.index ∘ t) (t 0) hx) (a (r.index ∘ t))
        (congrFun (vertical_zero a ha) (r.index ∘ t))
    · refine ⟨0,?_⟩
      rw [map_zero]
      funext s
      let y : SimplexCategory.toTop.obj ⦋q+1⦌ := Classical.choice inferInstance
      exact (ht ⟨s.val.down.hom y, (mem_piece t s.val).mp s.property y⟩).elim
  choose b hb using hb
  have e : differential (patches V) G q p b = c := funext hb
  refine ⟨V,hv,r,(-1 : ℤ)^p • b,?_⟩
  change (-1 : ℤ)^p • differential (patches V) G q p ((-1 : ℤ)^p • b) = c
  rw [map_smul,e,smul_smul,← mul_pow,neg_mul_neg,one_mul,one_pow,one_smul]

end ANNS.ChapterII.OrderedCech.TopologicalComparison.SingularEdge
