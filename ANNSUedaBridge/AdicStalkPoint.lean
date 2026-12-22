module

public import ANNSUedaBridge.AdicStalkDescent

/-! # ANNS IV.2.20–24. Pointwise Taylor evaluation of the completed structure sheaf at an isolated center -/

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


def pointRead (J : DefiningIdeal R) (p : C) (h : p ∈ U) : Sec J U →+* Fiber J p where
  toFun f := f.val ⟨p,h⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def value (J : DefiningIdeal R) (p : C) :
    Evaluation (presheaf J C) p (Fiber J p) where
  read _ h := pointRead J p h
  comp _ _ _ := rfl

theorem value_germ (J : DefiningIdeal R) (p : C) (h : p ∈ U) (s : Sec J U) :
    (value J p).hom ((presheaf J C).germ U p h s) = s.val ⟨p,h⟩ :=
  (value J p).formula h s

variable (J : DefiningIdeal R) {p : C} (hp : IsOpen ({p} : Set C))
include hp

theorem isolated_injective : Injective (value J p).hom := by
  intro a b e
  obtain ⟨U,h,s,rfl⟩ := (presheaf J C).exists_germ_eq a
  obtain ⟨V,k,t,rfl⟩ := (presheaf J C).exists_germ_eq b
  rw [value_germ,value_germ] at e
  let W : Opens C := ⟨{p},hp⟩
  let i : W ⟶ U := homOfLE (singleton_subset_iff.mpr h)
  let j : W ⟶ V := homOfLE (singleton_subset_iff.mpr k)
  apply (presheaf J C).germ_ext W (show p ∈ W from rfl) i j
  apply Subtype.ext
  funext q
  obtain ⟨y,hy⟩ := q
  have eq : y = p := hy
  subst y
  exact e

theorem isolated_surjective : Surjective (value J p).hom := by
  intro a
  let W : Opens C := ⟨{p},hp⟩
  let f : Family J W := fun q => (show p = q.val from Eq.symm q.property) ▸ a
  have r : Regular J f := by
    intro q n
    obtain ⟨x,hx⟩ := Ideal.Quotient.mk_surjective (level _ n (f q))
    obtain ⟨B,b,s,rfl⟩ := R.space.presheaf.exists_germ_eq x
    refine ⟨B,s,b,?_⟩
    filter_upwards [W.isOpen.mem_nhds q.property] with y hy
    intro v _
    have eq : y = q.val := (show y = p from hy).trans (Eq.symm q.property)
    subst eq
    exact hx.symm
  have h : p ∈ W := rfl
  refine ⟨(presheaf J C).germ W p h (⟨f,r⟩ : Sec J W),?_⟩
  rw [value_germ]

def isolatedEquiv (J : DefiningIdeal R) {p : C} (hp : IsOpen ({p} : Set C)) :
    (presheaf J C).stalk p ≃+* Fiber J p :=
  RingEquiv.ofBijective (value J p).hom ⟨isolated_injective J hp,isolated_surjective J hp⟩

end Model
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
