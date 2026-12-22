module

public import ANNSUedaBridge.FormalDiscReflect

/-! # ANNS IV.2.10. Polynomial representatives in every finite layer -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open scoped Classical
namespace FormalDisc

open Function MvPolynomial
open FormalPrinciple.Change
variable {σ A B : Type} [CommRing A] [CommRing B]

namespace Block

variable (D : Block σ A B)

theorem constant_diff (x : A) : D.incl (D.constant x) - x ∈ D.ideal := by
  change _ ∈ Ideal.span _
  rw [← D.kernel,RingHom.mem_ker,map_sub,D.split,sub_self]

theorem homogeneous_lift (n : ℕ) (x : A) (hx : x ∈ D.ideal ^ n) :
    ∃ p ∈ (idealOfVars σ B) ^ n, D.polynomials p - x ∈ D.ideal ^ (n+1) := by
  rw [← D.map_power n] at hx
  change x ∈ Submodule.span A (D.polynomials '' (↑((idealOfVars σ B) ^ n) : Set _)) at hx
  induction hx using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨p,hp,rfl⟩ := ha
    exact ⟨p,hp,by rw [sub_self];exact Ideal.zero_mem _⟩
  | zero => exact ⟨0,Ideal.zero_mem _,by rw [map_zero,sub_zero];exact Ideal.zero_mem _⟩
  | add x y _ _ ih jh =>
    obtain ⟨p,hp,e⟩ := ih
    obtain ⟨q,hq,f⟩ := jh
    refine ⟨p+q,Ideal.add_mem _ hp hq,?_⟩
    rw [map_add,add_sub_add_comm]
    exact Ideal.add_mem _ e f
  | smul r x _ ih =>
    obtain ⟨p,hp,e⟩ := ih
    refine ⟨C (D.constant r)*p,Ideal.mul_mem_left _ _ hp,?_⟩
    have b : (D.incl (D.constant r) - r) * D.polynomials p ∈ D.ideal ^ (n+1) := by
      rw [pow_succ']
      exact Ideal.mul_mem_mul (D.constant_diff r) ((D.orders n p).mp hp)
    have z := Ideal.add_mem _ b (Ideal.mul_mem_left _ r e)
    rw [map_mul,show D.polynomials (C (D.constant r)) = D.incl (D.constant r)
      from eval₂Hom_C _ _ _,smul_eq_mul]
    convert z using 1
    ring

theorem approximate (n : ℕ) (x : A) :
    ∃ p, D.polynomials p - x ∈ D.ideal ^ n := by
  induction n with
  | zero => exact ⟨0,by rw [pow_zero,Ideal.one_eq_top]; exact Submodule.mem_top⟩
  | succ n ih =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨q,_,hq⟩ := D.homogeneous_lift n _ hp
    refine ⟨p-q,?_⟩
    rw [map_sub,sub_right_comm]
    simpa only [neg_sub] using (D.ideal ^ (n+1)).neg_mem hq

theorem dense : Tower.DenseMap (idealOfVars σ B) D.ideal D.polynomials :=
  ⟨D.orders,D.approximate⟩

end Block

end FormalDisc
end
end ANNS.ChapterIV.JetTopology
