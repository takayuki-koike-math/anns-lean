module

public import ANNSUedaBridge.GlobalJetRigidity

/-! # ANNS IV.6.7. The coefficient norm is locally constant and detects zero sections. -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry Ueda.Formal TopologicalSpace
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}

namespace Line.GlobalJet
variable {m n k : ℕ} {J : Type} {Ω : Set X}

variable (A : System C J Ω) (s : layer C n)

def size (p : C) := ‖leading A p _ (mem_iUnion.mp (A.covers p.property)).choose_spec s‖

variable [T2Space X] (h : interior C = ∅) (hc : IsCompact C)
  (hr : ReducedAnalyticCurve C) (ha : A.Order 1)

include h ha in
theorem size_eq (p : C) (i : J) (hi : p.val ∈ A.domain i) :
    size A s p = ‖leading A p i hi s‖ := by
  have hj := (mem_iUnion.mp (A.covers p.property)).choose_spec
  unfold size
  rw [coeff_change A p i hi h ha s _ hj,norm_mul,norm_pow,
    A.unit_norm i _ p.val ⟨hi,hj⟩,one_pow,one_mul]

include h hc hr ha in
theorem constant_size : IsLocallyConstant (size A s) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro p
  obtain ⟨i,hi⟩ := mem_iUnion.mp (A.covers p.property)
  obtain ⟨W,hW,he⟩ := isOpen_induced_iff.mp
    ((locally A s h hc hr ha i).isOpen_fiber (chartCoeff A s i p.val))
  have hp : p.val ∈ W := by
    change (⟨p.val,p.property,hi⟩ : ↥(C ∩ A.domain i)) ∈ (Subtype.val : ↥(C ∩ A.domain i) → X) ⁻¹' W
    rw [he]
    rfl
  filter_upwards [continuous_subtypeVal.continuousAt.preimage_mem_nhds
    ((hW.inter (A.isOpen i)).mem_nhds ⟨hp,hi⟩)] with q hq
  change q.val ∈ W ∩ A.domain i at hq
  have hq' : (⟨q.val,q.property,hq.2⟩ : ↥(C ∩ A.domain i)) ∈
      (Subtype.val : ↥(C ∩ A.domain i) → X) ⁻¹' W := hq.1
  rw [he] at hq'
  have hv : chartCoeff A s i q.val = chartCoeff A s i p.val := hq'
  rw [size_eq A s h ha p i hi,size_eq A s h ha q i hq.2,← chartCoeff_eq,← chartCoeff_eq,hv]

include h ha in
theorem zero_of_size (hz : ∀ p : C, size A s p = 0) : s = 0 := by
  apply Subtype.ext
  apply ext
  intro p
  obtain ⟨i,hi⟩ := mem_iUnion.mp (A.covers p.property)
  obtain ⟨V,ho,hv,hs,a,hf,he⟩ := near A s p i hi
  have h0 : Main.scalarPointGerm V ho a hf p.val hv ∈ ideal C p.val := by
    refine (mem_centerStalkIdeal_representative _ _ _ _ a rfl).mpr ?_
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (ho.mem_nhds hv)] with x hx hx'
    have hh := hz ⟨x,hx⟩
    rw [size_eq A s h ha _ i (hs hx'),leading_value A _ _ _ h s _ (he _ hx')] at hh
    exact norm_eq_zero.mp hh
  change ev p n s.val = ev p n 0
  rw [map_zero]
  refine (show ev p n s.val = _ from he p hv).trans (Ideal.Quotient.eq_zero_iff_mem.mpr ?_)
  change _ ∈ ideal C p.val ^ (n+1)
  rw [pow_succ]
  exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (germ_mem A.toCover i p.val ⟨p.property,hi⟩) n) h0

end Line.GlobalJet

end
end ANNS.ChapterIV.SmoothCurve
