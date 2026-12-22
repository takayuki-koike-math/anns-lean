module

public import ANNSUedaBridge.FiniteJetNear

/-! # ANNS IV.2.21–22. Identification of every finite jet stalk with the quotient of the analytic local ring -/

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
namespace JetStage


variable {B A : Opens R.space}

def pointRead (J : DefiningIdeal R) (n : ℕ) (p : C) (h : p ∈ U) :
    Sec J n U →+* Fiber J n p where
  toFun f := f.val ⟨p,h⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def value (J : DefiningIdeal R) (n : ℕ) (p : C) :
    Evaluation (presheaf J n C) p (Fiber J n p) where
  read _ h := pointRead J n p h
  comp _ _ _ := rfl

theorem value_germ (J : DefiningIdeal R) (n : ℕ) (p : C) (h : p ∈ U) (s : Sec J n U) :
    (value J n p).hom ((presheaf J n C).germ U p h s) = s.val ⟨p,h⟩ :=
  (value J n p).formula h s

theorem value_injective (J : DefiningIdeal R) (n : ℕ) (p : C) :
    Injective (value J n p).hom := by
  intro a b e
  obtain ⟨U,h,s,rfl⟩ := (presheaf J n C).exists_germ_eq a
  obtain ⟨V,k,t,rfl⟩ := (presheaf J n C).exists_germ_eq b
  rw [value_germ,value_germ] at e
  obtain ⟨S,v,l,d⟩ := eventually_nhds_iff.mp (locally_equal (U:=U) (V:=V) s t p h k e)
  let W : Opens C := (U ⊓ V) ⊓ ⟨S,l⟩
  let i : W ⟶ U := homOfLE (inf_le_left.trans inf_le_left)
  let j : W ⟶ V := homOfLE (inf_le_left.trans inf_le_right)
  apply (presheaf J n C).germ_ext W ⟨⟨h,k⟩,d⟩ i j
  exact Subtype.ext (funext fun q : W => v q.val q.property.2 (i.le q.property) (j.le q.property))

theorem value_onto (J : DefiningIdeal R) (n : ℕ) (p : C) :
    Surjective (value J n p).hom := by
  intro a
  obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨B,b,s,rfl⟩ := R.space.presheaf.exists_germ_eq r
  let U := Model.onCenter C B
  let u (q : U) : q.val.val ∈ B := q.property
  exact ⟨(presheaf J n C).germ U p b (fromOpen J n u s),value_germ J n p b (fromOpen J n u s)⟩

def stalkEquiv (J : DefiningIdeal R) (n : ℕ) (p : C) :
    (presheaf J n C).stalk p ≃+* Jet (J.atPoint p.val) n :=
  RingEquiv.ofBijective (value J n p).hom ⟨value_injective J n p,value_onto J n p⟩

end JetStage
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
