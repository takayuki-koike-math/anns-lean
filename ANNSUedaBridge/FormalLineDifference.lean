module

public import ANNSUedaBridge.FormalBundleIff

/-! # ANNS IV.6.1–4 and IV.6.15. The line of homomorphisms on a common refinement -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

open CategoryTheory Opposite
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence ThickModel QuotientCoherence
open scoped Classical
open RossiTest
namespace FormalPrinciple
variable {X : Type} [TopologicalSpace X] {L : ComplexGeometry.Atlas X}
    {x : X} {f g : X → ℂ} {U V : Opens X} {Z : Set X} {n : ℕ}

variable {I K : Type} {J : DefiningIdeal L.object}

namespace Transition
variable {P : Transition L I}

variable {Q' : Transition L K}

/-- A section of difference P Q' acts from Q' to P. -/
def difference (P : Transition L I) (Q' : Transition L K) : Transition L (I × K) where
  U s := P.U s.1 ⊓ Q'.U s.2
  g s t := P.g s.1 t.1 * Q'.g t.2 s.2
  hol _ _ _ h k := good_mul (P.hol _ _ _ h.1 k.1) (Q'.hol _ _ _ k.2 h.2)
  ne _ _ _ h k := mul_ne_zero (P.ne _ _ _ h.1 k.1) (Q'.ne _ _ _ k.2 h.2)
  law s t v x h k l := by
    simp only [Pi.mul_apply]
    rw [mul_mul_mul_comm,P.law _ _ _ _ h.1 k.1 l.1,
      mul_comm (Q'.g t.2 s.2 x),Q'.law _ _ _ _ l.2 k.2 h.2]

theorem covers_difference (p : P.Covers Z) (q : Q'.Covers Z) :
    (P.difference Q').Covers Z := by
  intro x hx
  obtain ⟨i,h⟩ := p x hx
  obtain ⟨k,v⟩ := q x hx
  exact ⟨(i,k),h,v⟩

theorem difference_formula {s t : I × K} (hs : x ∈ (P.difference Q').U s)
    (ht : x ∈ (P.difference Q').U t) {a b : ℂ} :
    (P.difference Q').g s t x * a = b ↔
    P.g s.1 t.1 x * a = b * Q'.g s.2 t.2 x := by
  change P.g s.1 t.1 x * Q'.g t.2 s.2 x * a = _ ↔ _
  rw [← mul_left_inj' (Q'.ne s.2 t.2 x hs.2 ht.2)]
  have r := (Q'.law _ _ _ _ ht.2 hs.2 ht.2).trans (Q'.self _ ht.2)
  rw [mul_right_comm (P.g s.1 t.1 x) _ a,mul_assoc,r,mul_one]

end Transition
end FormalPrinciple
end
end ANNS.ChapterIV.JetTopology
