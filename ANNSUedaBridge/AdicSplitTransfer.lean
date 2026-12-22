module

public import ANNSUedaBridge.AdicMapLimit

/-! # ANNS IV.2.20. Dense comparisons respect composition and isomorphisms -/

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

namespace FormalPrinciple.Change.Tower.DenseMap
variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C] {I : Ideal A}
    {D : Ideal B} {E : Ideal C} {f : A →+* B} {g : B →+* C}

theorem comp (q : DenseMap D E g) (p : DenseMap I D f) : DenseMap I E (g.comp f) where
  orders n a := (p.orders n a).trans (q.orders n (f a))
  approx n c := by
    obtain ⟨b,hb⟩ := q.approx n c
    obtain ⟨a,ha⟩ := p.approx n b
    have t := (q.orders n _).mp ha
    rw [map_sub] at t
    exact ⟨a,by simpa only [RingHom.comp_apply,sub_add_sub_cancel] using (E ^ n).add_mem t hb⟩

theorem of_equiv (e : A ≃+* B) (h : I.map e.toRingHom = D) :
    DenseMap I D e.toRingHom where
  orders n a := by
    rw [← h,← Ideal.map_pow,Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective]
    exact ⟨fun p => ⟨a,p,rfl⟩,fun ⟨b,v,t⟩ => e.injective t ▸ v⟩
  approx n b := by
    obtain ⟨a,rfl⟩ := e.surjective b
    exact ⟨a,by change e a - e a ∈ _;rw [sub_self];exact zero_mem _⟩

end FormalPrinciple.Change.Tower.DenseMap
end
end ANNS.ChapterIV.JetTopology
