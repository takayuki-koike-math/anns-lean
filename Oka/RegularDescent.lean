module

public import Oka.RegularStep

/-! Surjectivity for the full sequence forces surjectivity at the first stage provided the tail comparison is injective. -/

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
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (hf : ProperSupport f M) (hM : Coherent R M)

include a b hf hM

theorem head_onto (hv : Vanishes D l p)
    (k : Function.Injective (Adic.compare u (fibre u M z) q c p l))
    (e : Function.Surjective (toCut u q c p M (z :: l))) :
    Function.Surjective (pushMap u q c p (proj u M z)) := by
  apply onto_modulo D c p (res u M z q) b
    (grauert_on_support u a b hf hM q).1
    (grauert_on_support u a b (hf.mono (fibre_support u M z)) (fibre_coherent u M z hM) q)
    hv
  intro x
  obtain ⟨y,hy⟩ := e (toCut u q c p (fibre u M z) l x)
  refine ⟨y,tail_kernel u (fibre u M z) q c p k _ ?_⟩
  rw [map_sub]
  exact sub_eq_zero.mpr (hy.symm.trans (toCut_cons u q c p (M := M) z l y))

theorem injective_of_onto (h : Resolves u M c p l) (hv : Vanishes D l p)
    (e : Function.Surjective (toCut u q c p M l)) :
    Function.Injective (Adic.compare u M q c p l) := by
  induction l generalizing M with
  | nil =>
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨y,rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change pushMap u q c p (𝟙 M) y = 0 at hx
    rw [push_id] at hx
    rw [hx]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.zero_mem _)
  | cons z l ih =>
    obtain ⟨hz,hl⟩ := (resolves_cons u M c p).mp h
    have v : Vanishes D l p := fun t ht => hv t (List.mem_cons_of_mem _ ht)
    have k := ih (fibre u M z) (hf.mono (fibre_support u M z)) (fibre_coherent u M z hM)
      hl v (tail_onto u M q c p e)
    exact cons_kernel u M q c p hz (head_onto u M q c p a b hf hM v k e) k

theorem compare_iff (h : Resolves u M c p l) (hv : Vanishes D l p) :
    Function.Bijective (Adic.compare u M q c p l) ↔
      Function.Surjective (Adic.compare u M q c p l) :=
  ⟨fun e => e.2,fun e => ⟨injective_of_onto u M q c p a b hf hM h hv
    ((onto_iff u M q c p l).mp e),e⟩⟩
end Oka.Grauert.RegularSequence
