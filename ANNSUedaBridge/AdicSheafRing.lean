module

public import ANNSUedaBridge.AdicSheafPredicate

/-! # ANNS IV.6.1–4 and IV.6.15. Ring of sections on an open of the center -/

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

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open scoped Classical
namespace FormalPrinciple.Change
variable {R : LocRingSpC} {J D : DefiningIdeal R} {C : Set R.space} {U V : Opens C}
  {x : R.space} {m n : ℕ}

open Tower
namespace Model

variable {f g : Family J U}

theorem reg_add (hf : Regular J f) (hg : Regular J g) : Regular J (f + g) := by
  intro p n
  obtain ⟨B,s,h,u⟩ := hf p n
  obtain ⟨A,t,k,v⟩ := hg p n
  let i : B ⊓ A ≤ B := inf_le_left
  let j : B ⊓ A ≤ A := inf_le_right
  refine ⟨B ⊓ A,R.space.presheaf.map (homOfLE i).op s +
    R.space.presheaf.map (homOfLE j).op t,⟨h,k⟩,?_⟩
  filter_upwards [u,v] with y a b
  intro l w
  rw [Pi.add_apply,map_add,a l (i w),b l (j w),map_add,germAt_res,germAt_res,map_add]

theorem reg_mul (hf : Regular J f) (hg : Regular J g) : Regular J (f * g) := by
  intro p n
  obtain ⟨B,s,h,u⟩ := hf p n
  obtain ⟨A,t,k,v⟩ := hg p n
  let i : B ⊓ A ≤ B := inf_le_left
  let j : B ⊓ A ≤ A := inf_le_right
  refine ⟨B ⊓ A,R.space.presheaf.map (homOfLE i).op s *
    R.space.presheaf.map (homOfLE j).op t,⟨h,k⟩,?_⟩
  filter_upwards [u,v] with y a b
  intro l w
  rw [Pi.mul_apply,map_mul,a l (i w),b l (j w),map_mul,germAt_res,germAt_res,map_mul]

def sections (J : DefiningIdeal R) (U : Opens C) : Subring (Family J U) where
  carrier := {f | Regular J f}
  add_mem' := reg_add
  mul_mem' := reg_mul
  neg_mem' := by
    intro f hf p n
    obtain ⟨B,s,b,t⟩ := hf p n
    refine ⟨B,-s,b,?_⟩
    filter_upwards [t] with y hy
    intro h u
    rw [Pi.neg_apply,map_neg,hy h u,map_neg,map_neg]
  zero_mem' := fun p n => ⟨⊤,0,trivial,Eventually.of_forall fun _ _ _ => by
    rw [Pi.zero_apply,map_zero,map_zero,map_zero]⟩
  one_mem' := fun p n => ⟨⊤,1,trivial,Eventually.of_forall fun _ _ _ => by
    rw [Pi.one_apply,map_one,map_one,map_one]⟩

end Model
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
