module

public import ANNSUedaBridge.ConvexDescent

/-! # ANNS IV.1.44. Exact vanishing test for the algebraic limit with the final topology. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

namespace Sequence
variable (A : Sequence)

/-- No closure occurs in the zero test for the locally convex direct limit. -/
theorem leg_zero (i : ℕ) (x : A.E i) :
    A.leg i x = 0 ↔ ∃ j,∃ h : i ≤ j,A.move i j h x = 0 := by
  let _ : DirectedSystem A.E (fun {i j} h => ⇑(A.maps i j h)) :=
    ⟨fun {i} x => A.same i x,fun {k j i} h l y => A.chain i j k h l y⟩
  constructor
  · exact fun h => Module.DirectLimit.of.zero_exact (f:=A.maps) (i:=i) (x:=x) h
  rintro ⟨j,h,hx⟩
  rw [← A.leg_move h x,hx,map_zero]

theorem leg_injective (h : ∀ i j (l : i ≤ j),Injective (A.move i j l)) (i : ℕ) :
    Injective (A.leg i) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨j,l,hj⟩ := (A.leg_zero i x).mp hx
  exact h i j l (hj.trans (map_zero _).symm)

end Sequence
end
end ANNS.ChapterIV.JetTopology
