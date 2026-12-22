module

public import ANNSUedaBridge.FormalDiscBlock

/-! # ANNS IV.2.10. Dividing a difference lowers total order by at most one -/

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

theorem diff_pow (i : σ) (n : ℕ) (z : A) (hz : z ∈ D.ideal ^ (n+1)) :
    ∃ b ∈ D.ideal ^ n, z - D.zeroAt i z = D.w i * b := by
  induction n generalizing z with
  | zero =>
    obtain ⟨b,hb⟩ := D.difference i z
    exact ⟨b,by rw [pow_zero,Ideal.one_eq_top]; exact Submodule.mem_top,hb⟩
  | succ n ih =>
    rw [pow_succ',← Ideal.smul_eq_mul] at hz
    refine Submodule.smul_induction_on hz ?_ ?_
    · intro r hr x hx
      obtain ⟨a,ha⟩ := D.difference i r
      obtain ⟨b,hb,k⟩ := ih x hx
      have w : D.zeroAt i r * b ∈ D.ideal ^ (n+1) := by
        rw [pow_succ']
        exact Ideal.mul_mem_mul (D.zeroAt_mem i hr) hb
      refine ⟨a*x+D.zeroAt i r*b,
        (D.ideal ^ (n+1)).add_mem (Ideal.mul_mem_left _ a hx) w,?_⟩
      rw [smul_eq_mul,map_mul]
      calc
        _ = (r - D.zeroAt i r) * x + D.zeroAt i r * (x - D.zeroAt i x) := by ring
        _ = _ := by rw [ha,k]; ring
    rintro x y ⟨a,ha,pa⟩ ⟨b,hb,pb⟩
    refine ⟨a+b,(D.ideal ^ (n+1)).add_mem ha hb,?_⟩
    rw [map_add,mul_add,← pa,← pb]
    ring

end Block

end FormalDisc
end
end ANNS.ChapterIV.JetTopology
