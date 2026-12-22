module

public import ANNSUedaBridge.FormalJetFrame

/-! # ANNS IV.6.15, arbitrary dimension. Values of compatible frames on the support -/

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

def residue (hx : x ∈ J.support) (n : ℕ) : Q J n x →+* ℂ :=
  Ideal.Quotient.lift ((J.atPoint x)^(n+1)) (L.object.germValue x) (by
    intro a ha
    apply RingHom.mem_ker.mpr
    apply (L.object.germValue_eq_zero _ _).mpr
    exact IsLocalRing.le_maximalIdeal (J.mem_support.mp hx) (Ideal.pow_le_self (Nat.succ_ne_zero _) ha))

theorem residue_proj (hx : x ∈ J.support) (n : ℕ) (hf : L.Good f x) :
    residue (J:=J) hx n (proj J n x (germ L x f)) = f x :=
  value_germ hf

theorem residue_down (hx : x ∈ J.support) {m : ℕ} (h : m ≤ n) (a : Q J n x) :
    residue hx m (down J x h a) = residue hx n a := by
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
  rfl

namespace Frame
variable (a : Frame P J n)
def eval (i : I) (x : X) (hx : x ∈ J.support) (hi : x ∈ P.U i) : ℂ :=
  residue hx n (a.val i x hx hi).val

theorem nonzero (i : I) (hx : x ∈ J.support) (hi : x ∈ P.U i) :
    a.eval i x hx hi ≠ 0 :=
  ((a.val i x hx hi).isUnit.map (residue hx n)).ne_zero

theorem ratio (i j : I) (hx : x ∈ J.support) (hi : x ∈ P.U i) (hj : x ∈ P.U j) :
    P.g i j x * a.eval j x hx hj = a.eval i x hx hi := by
  have k := congrArg (residue hx n) (a.glues i j x hx hi hj)
  rwa [map_mul,residue_proj hx n (P.hol _ _ _ hi hj)] at k

end Frame

theorem Completed.eval_eq (a : Completed P J) (i : I) (x : X) (hx : x ∈ J.support)
    (hi : x ∈ P.U i) (n : ℕ) :
    (a.frame n).eval i x hx hi = (a.frame 0).eval i x hx hi := by
  unfold Frame.eval
  rw [← a.compatible n 0 (Nat.zero_le _) i x hx hi,residue_down]

end Transition
end FormalPrinciple
end
end ANNS.ChapterIV.JetTopology
