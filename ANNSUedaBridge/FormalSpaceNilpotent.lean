module

public import ANNSUedaBridge.FormalSpaceCriterion

/-! # ANNS IV.2.18. A locally nilpotent power makes a single truncation detect germs of the entire completion -/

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
namespace FormalSpace
open JetStage


variable {A B : Opens J.base} {p : J.base}

theorem nil_level {S : Type} [CommRing S] {I : Ideal S} (e : I ^ (n+1) = ⊥) :
    Injective (level I n) := by
  have v {l : ℕ} (h : n ≤ l) : Injective (lower I h) := by
    intro a b k
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective b
    have t : a - b ∈ I ^ (n+1) := Ideal.Quotient.eq.mp k
    rw [e,Ideal.mem_bot,sub_eq_zero] at t
    rw [t]
  intro a b k
  apply Tower.ext
  intro m
  have u : level I (max n m) a = level I (max n m) b := by
    apply v (le_max_left n m)
    rw [compat,compat,k]
  exact (compat a (le_max_right n m)).symm.trans
    ((congrArg (lower I (le_max_right n m)) u).trans (compat b _))

theorem detects_germs (p : J.base) (e : ∀ᶠ x in 𝓝 p.val, (J.atPoint x)^(n+1) = ⊥) :
    Injective (reduction J p n) := by
  intro a b k
  obtain ⟨A,h,s,rfl⟩ := (Model.presheaf J J.support).exists_germ_eq a
  obtain ⟨B,v,t,rfl⟩ := (Model.presheaf J J.support).exists_germ_eq b
  rw [reduction_formula,reduction_formula,Model.value_germ,Model.value_germ] at k
  have u := locally_equal (U:=A) (V:=B) (truncate J n A s) (truncate J n B t) p h v k
  have d : ∀ᶠ y in 𝓝 p, ∀ i : y ∈ A, ∀ j : y ∈ B, s.val ⟨y,i⟩ = t.val ⟨y,j⟩ := by
    filter_upwards [u,continuous_subtypeVal.continuousAt (x:=p) |>.eventually e] with y hy ey
    exact fun i j => nil_level ey (hy i j)
  obtain ⟨L,q,o,l⟩ := eventually_nhds_iff.mp d
  let W : Opens J.base := (A ⊓ B) ⊓ ⟨L,o⟩
  let i : W ⟶ A := homOfLE (inf_le_left.trans inf_le_left)
  let j : W ⟶ B := homOfLE (inf_le_left.trans inf_le_right)
  apply (Model.presheaf J J.support).germ_ext W ⟨⟨h,v⟩,l⟩ i j
  exact Subtype.ext (funext fun y : W => q y.val y.property.2 (i.le y.property) (j.le y.property))

end FormalSpace
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
