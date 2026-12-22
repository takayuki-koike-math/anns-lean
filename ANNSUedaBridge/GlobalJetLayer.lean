module

public import ANNSUedaBridge.GlobalJetSpace

/-! # ANNS IV.6.7. Identifying the kernel of restriction with the top layer. -/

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

/-- Sections supported in the last layer Iⁿ/Iⁿ⁺¹, including n=0. -/
def layer (C : Set X) (n : ℕ) : Submodule ℂ (Space C n) where
  carrier := {s | ∀ p : C, ∃ v : Stalk p.val, v ∈ ideal C p.val ^ n ∧
    Ideal.Quotient.mk _ v = ev p n s}
  zero_mem' p := ⟨0,Ideal.zero_mem _,by rw [map_zero,map_zero]⟩
  add_mem' := by
    intro a b ha hb p
    obtain ⟨v,hv,e⟩ := ha p
    obtain ⟨w,hw,f⟩ := hb p
    exact ⟨v+w,(ideal C p.val ^ n).add_mem hv hw,by rw [map_add,map_add,e,f]⟩
  smul_mem' := by
    intro z a h p
    obtain ⟨v,hv,e⟩ := h p
    exact ⟨scalar p.val z * v,Ideal.mul_mem_left _ _ hv,by rw [ev_smul,map_mul,e]⟩

theorem layer_zero (C : Set X) : layer C 0 = ⊤ := by
  apply eq_top_iff.mpr
  intro s _ p
  obtain ⟨v,hv⟩ := Ideal.Quotient.mk_surjective (ev p 0 s)
  exact ⟨v,by simp,hv⟩

theorem layer_succ (C : Set X) (n : ℕ) :
    layer C (n+1) = LinearMap.ker (down C (Nat.le_succ n)) := by
  apply SetLike.ext
  intro s
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    apply ext
    intro p
    obtain ⟨v,hv,e⟩ := h p
    rw [ev_down,← e,map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hv
  intro h p
  obtain ⟨v,hv⟩ := Ideal.Quotient.mk_surjective (ev p (n+1) s)
  refine ⟨v,Ideal.Quotient.eq_zero_iff_mem.mp ?_,hv⟩
  have he := congrArg (ev p n) h
  rw [ev_down,← hv,map_zero] at he
  exact he

theorem representative (s : layer C n) (p : C) :
    ∃ v : Stalk p.val, v ∈ ideal C p.val ^ n ∧ Ideal.Quotient.mk _ v = ev p n s.val :=
  s.property p

end Line.GlobalJet

end
end ANNS.ChapterIV.SmoothCurve
