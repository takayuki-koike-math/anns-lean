module

public import Oka.FormalFibreFunctions

/-! A uniform finite test for extending classes on infinitesimal fibres to a compatible family of all orders. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FormalFibre
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Horseshoe
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {V W U : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g)
variable {M N : SheafOfModules.{0} R} {L : SheafOfModules.{0} S}
open Cartan Parameter ComplexStalk
variable (M) (z : Coeff S ⊤) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
open OnFibre
variable [T2Space X] [T1Space Y]
variable (a : Atlas A) (hp : ZeroOnlyAt D z p)


/-- The classes on the n-th neighbourhood which extend simultaneously to every order. -/
def extendable (n : ℕ) : Submodule ℂ ↥(level u M z q c p n) :=
  LinearMap.range ((LinearMap.proj n).comp (Tower.limit (restrictions u M z q c p)).subtype)

omit [T2Space X] [T1Space Y] in
theorem mem_extendable (n : ℕ) (x : level u M z q c p n) :
    x ∈ extendable u M z q c p n ↔ ∃ y : sections u M z q c p, y.val n = x := Iff.rfl

omit [T2Space X] [T1Space Y] in
theorem extendable_le (k n : ℕ) :
    extendable u M z q c p n ≤ (restrictions u M z q c p k n).range := by
  intro x hx
  obtain ⟨y,rfl⟩ := (mem_extendable u M z q c p n x).mp hx
  exact ⟨_,y.property k n⟩

def fromGerm (x : G c (Parameter.image u M q) p) :
    completion D c (Parameter.image u M q) p z :=
  ⟨fun _ => Submodule.Quotient.mk x,fun _ _ => rfl⟩

theorem range_le (n : ℕ) :
    (change u M z q c p a hp n).range ≤ extendable u M z q c p n := by
  rintro _ ⟨x,rfl⟩
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact ⟨formal u M z q c p a hp (fromGerm u M z q c p x),
    formal_apply u M z q c p a hp _ n⟩

theorem range_of_images (k n : ℕ)
    (e : (images u M z q c p k n).range ≤ (adicMap u M z q c p n).range) :
    (restrictions u M z q c p k n).range ≤ (change u M z q c p a hp n).range := by
  rintro _ ⟨x,rfl⟩
  obtain ⟨x,rfl⟩ := (atLevel u M z q c p a hp (k+n)).surjective x
  obtain ⟨y,hy⟩ := e ⟨x,rfl⟩
  exact ⟨y,(congrArg (atLevel u M z q c p a hp n) hy).trans
    (compatible_level u M z q c p a hp k n x).symm⟩

variable [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (b : Atlas B) (hf : ProperSupport f M) (hM : Coherent R M)

include a b hp hf hM in
theorem stabilized_range :
    ∃ k : ℕ, ∀ n : ℕ, (restrictions u M z q c p k n).range =
      (change u M z q c p a hp n).range := by
  obtain ⟨k,hk⟩ := Principal.stabilized_range u M z q c p a b hf hM
  exact ⟨k,fun n => le_antisymm (range_of_images u M z q c p a hp k n (hk n).le)
    ((range_le u M z q c p a hp n).trans (extendable_le u M z q c p k n))⟩

include a b hp hf hM in
theorem extendable_eq (n : ℕ) :
    extendable u M z q c p n = (change u M z q c p a hp n).range := by
  obtain ⟨k,hk⟩ := stabilized_range u M z q c p a hp b hf hM
  exact le_antisymm ((extendable_le u M z q c p k n).trans (hk n).le)
    (range_le u M z q c p a hp n)

include a b hp hf hM in
theorem finite_test :
    ∃ k : ℕ, ∀ n : ℕ, extendable u M z q c p n =
      (restrictions u M z q c p k n).range := by
  obtain ⟨k,hk⟩ := stabilized_range u M z q c p a hp b hf hM
  exact ⟨k,fun n => (extendable_eq u M z q c p a hp b hf hM n).trans (hk n).symm⟩

end Oka.Grauert.FormalFibre
