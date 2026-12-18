module

public import ANNS.ChapterIII.SupportEquations

/-! # ANNS III.2.36. Projecting a finite system of relations through a surjective local presentation -/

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
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace QuotientCoherence

variable {I L N : Type} [Fintype I] [Fintype L] [Fintype N]

variable {B C : Type}

section
variable [Ring B]

structure Generates (s : I → B) (G : L → I → B) : Prop where
  relations : ∀ l, ∑ i, G l i * s i = 0
  spans : ∀ a : I → B, ∑ i, a i * s i = 0 → ∃ b : L → B, ∀ i, ∑ l, b l * G l i = a i

end

variable [CommRing B] [CommRing C]

variable (q : B →+* C) (hq : Function.Surjective q) (f : I → B) (g : N → B)
    (hk : RingHom.ker q = Ideal.span (Set.range g))

include hq hk in
theorem complete (a : I → C) (ha : ∑ i, a i * q (f i) = 0) :
    ∃ b : I ⊕ N → B, ∑ i, b i * Sum.elim f g i = 0 ∧ ∀ i, q (b (.inl i)) = a i := by
  choose c hc using fun i ↦ hq (a i)
  have hm : -(∑ i, c i * f i) ∈ Ideal.span (Set.range g) := by
    rw [← hk,RingHom.mem_ker,map_neg,map_sum]
    simp only [map_mul,hc,ha,neg_zero]
  obtain ⟨d,hd⟩ := (Submodule.mem_span_range_iff_exists_fun B).mp hm
  refine ⟨Sum.elim c d,?_,hc⟩
  rw [Fintype.sum_sum_type]
  exact (congrArg ((∑ i, c i * f i) + ·) hd).trans (add_neg_cancel _)

include hq hk in
theorem project (G : L → I ⊕ N → B) (h : Generates (Sum.elim f g) G) :
    Generates (fun i ↦ q (f i)) (fun l i ↦ q (G l (.inl i))) := by
  constructor
  · intro l
    have hz (j) : q (g j) = 0 :=
      RingHom.mem_ker.mp (hk.ge (Ideal.subset_span ⟨j,rfl⟩))
    have e := congrArg q (h.relations l)
    rw [Fintype.sum_sum_type,map_add,map_sum,map_sum,map_zero] at e
    simpa only [Sum.elim_inl,Sum.elim_inr,map_mul,hz,mul_zero,Finset.sum_const_zero,add_zero]
      using e
  intro a ha
  obtain ⟨b,hb,hc⟩ := complete q hq f g hk a ha
  obtain ⟨d,hd⟩ := h.spans b hb
  refine ⟨fun l ↦ q (d l),fun i ↦ ?_⟩
  have e := congrArg q (hd (.inl i))
  simpa only [map_sum,map_mul,hc] using e

end QuotientCoherence

end ANNS.ChapterIII.ComplexGeometry
