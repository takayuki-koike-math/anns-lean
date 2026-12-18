module

public import Oka.RegularDescent

/-! For regular coefficients the comparison is bijective if the successive degree q+1 images have no new parameter torsion. Over a proper support at a common zero this condition is also necessary. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.RegularSequence
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Parameter ComplexStalk Adic
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable (M) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable {z w : Coeff S ⊤} {l m : List (Coeff S ⊤)}

theorem compare_of_stagewise (h : Resolves u M c p l) (k : Stagewise u M (q+1) c p l) :
    Function.Bijective (Adic.compare u M q c p l) := by
  induction l generalizing M with
  | nil =>
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨y,rfl⟩ := Submodule.Quotient.mk_surjective _ x
      change pushMap u q c p (𝟙 M) y = 0 at hx
      rw [push_id] at hx
      exact (Submodule.Quotient.mk_eq_zero _).mpr (hx.symm ▸ Submodule.zero_mem _)
    · apply (onto_iff u M q c p []).mpr
      exact fun y => ⟨y,push_id u q c p y⟩
  | cons z l ih =>
    obtain ⟨hz,hl⟩ := (resolves_cons u M c p).mp h
    obtain ⟨kz,kl⟩ := (stagewise_cons u M (q+1) c p).mp k
    have i := ih (fibre u M z) hl kl
    have e := (factor_onto u M q c p hz).2 kz
    exact ⟨cons_kernel u M q c p hz e i.1,(onto_iff u M q c p _).2
      (cons_onto u M q c p e ((onto_iff u _ q c p _).1 i.2))⟩


variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (hf : ProperSupport f M) (hM : Coherent R M)
include a b hf hM

theorem stagewise_of_onto (h : Resolves u M c p l) (hv : Vanishes D l p)
    (e : Function.Surjective (toCut u q c p M l)) :
    Stagewise u M (q+1) c p l := by
  induction l generalizing M with
  | nil => trivial
  | cons z l ih =>
    obtain ⟨hz,hl⟩ := (resolves_cons u M c p).mp h
    have v : Vanishes D l p := fun t ht => hv t (List.mem_cons_of_mem _ ht)
    have zf := hf.mono (fibre_support u M z)
    have zm := fibre_coherent u M z hM
    have k := tail_onto u M q c p e
    have i := injective_of_onto u (fibre u M z) q c p a b zf zm hl v k
    exact (stagewise_cons u M _ c p).mpr ⟨(factor_onto u M q c p hz).mp
      (head_onto u M q c p a b hf hM v i e),ih _ zf zm hl v k⟩

theorem criterion (h : Resolves u M c p l) (hv : Vanishes D l p) :
    Function.Bijective (Adic.compare u M q c p l) ↔ Stagewise u M (q+1) c p l :=
  ⟨fun e => stagewise_of_onto u M q c p a b hf hM h hv
    ((onto_iff u M q c p l).mp e.2),compare_of_stagewise u M q c p h⟩
end Oka.Grauert.RegularSequence
