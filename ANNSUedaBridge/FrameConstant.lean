module

public import ANNSUedaBridge.JetClasses

/-! # ANNS IV.8.7. Rigidity of the entire leading germ, including degree zero. -/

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

variable (A : System C J Ω) (s : layer C k)
variable [T2Space X] (h : interior C = ∅) (hc : IsCompact C)
    (hr : ReducedAnalyticCurve C)

variable (ha : A.Order 1)
include h hc hr ha

theorem near_constant (p : C) (i : J) (hi : p.val ∈ A.domain i) :
    ∃ W : Set X, IsOpen W ∧ p.val ∈ W ∧ W ⊆ A.domain i ∧
    ∀ (q : C) (hq : q.val ∈ A.domain i), q.val ∈ W →
      leading A q i hq s = leading A p i hi s := by
  obtain ⟨D,ho,e⟩ := isOpen_induced_iff.mp
    ((locally A s h hc hr ha i).isOpen_fiber (chartCoeff A s i p.val))
  have hp : p.val ∈ D := by
    change (⟨p.val,p.property,hi⟩ : ↥(C ∩ A.domain i)) ∈
      (Subtype.val : ↥(C ∩ A.domain i) → X) ⁻¹' D
    rw [e]
    rfl
  refine ⟨_,ho.inter (A.isOpen i),⟨hp,hi⟩,inter_subset_right,?_⟩
  intro q hq hq'
  have he : (⟨q.val,q.property,hq⟩ : ↥(C ∩ A.domain i)) ∈
      (Subtype.val : ↥(C ∩ A.domain i) → X) ⁻¹' D := hq'.1
  rw [e] at he
  rw [← chartCoeff_eq,← chartCoeff_eq]
  exact he

theorem constant_leading_germ (p : C) (i : J) (hi : p.val ∈ A.domain i) :
    ev p k s.val = Ideal.Quotient.mk _
      (germ A.toCover i p.val hi ^ k * scalar p.val (leading A p i hi s)) := by
  obtain ⟨V,ho,hv,hs,a,hf,he⟩ := near A s p i hi
  obtain ⟨W,hw,hp,_,hj⟩ := near_constant A s h hc hr ha p i hi
  have hd : Main.scalarPointGerm V ho a hf p.val hv -
      scalar p.val (leading A p i hi s) ∈ ideal C p.val := by
    refine (mem_centerStalkIdeal_representative _ _ _ _
      (fun x => a x - leading A p i hi s) rfl).mpr ?_
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      ((ho.inter hw).mem_nhds ⟨hv,hp⟩)] with x hx hx'
    refine sub_eq_zero.mpr ?_
    exact (leading_value A ⟨x,hx⟩ i (hs hx'.1) h s _ (he _ hx'.1)).symm.trans
      (hj _ _ hx'.2)
  refine (show ev p k s.val = _ from he p hv).trans (Ideal.Quotient.eq.mpr ?_)
  rw [← mul_sub,pow_succ]
  exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (germ_mem A.toCover i p.val ⟨p.property,hi⟩) k) hd

end Line.GlobalJet

end
end ANNS.ChapterIV.SmoothCurve
