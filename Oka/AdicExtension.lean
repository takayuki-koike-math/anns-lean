module

public import Oka.AdicFibreSupport

/-! A compatible lift to all orders is detected by a single restriction, at a depth independent of the cohomological degree. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Adic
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
variable {z w t : Coeff S ⊤}
variable (M) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable (l : List (Coeff S ⊤))
open OnFibre
variable [T2Space X] [T1Space Y]
variable (a : Atlas A) (hp : Only D l p)


def extendable (n : ℕ) : Submodule ℂ ↥(onLevel u M q c p l n) :=
  LinearMap.range ((LinearMap.proj n).comp (Tower.limit (restrictions u M q c p l)).subtype)

omit [T2Space X] [T1Space Y] in
theorem extendable_le (k n : ℕ) :
    extendable u M q c p l n ≤ (restrictions u M q c p l k n).range := by
  rintro _ ⟨x,rfl⟩
  exact ⟨_,x.property k n⟩

def ofGerm (x : E u q c p M) : completed D c p (Parameter.image u M q) l :=
  ⟨fun _ => Submodule.Quotient.mk x,fun _ _ => rfl⟩

theorem range_le (n : ℕ) :
    (change u M q c p l a hp n).range ≤ extendable u M q c p l n := by
  rintro _ ⟨x,rfl⟩
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact ⟨onFibre u M q c p l a hp (ofGerm u M q c p l x),rfl⟩

theorem range_equal {k n : ℕ} (e : Estimate u M c p (mixed l (k+n)) (mixed l n)) :
    (restrictions u M q c p l k n).range = (change u M q c p l a hp n).range := by
  apply le_antisymm _ ((range_le u M q c p l a hp n).trans (extendable_le u M q c p l k n))
  rintro _ ⟨x,rfl⟩
  obtain ⟨x,rfl⟩ := (fibreEquiv u M q c p l a hp (k+n)).surjective x
  obtain ⟨y,hy⟩ := (step_range u M q c p e).le ⟨x,rfl⟩
  exact ⟨y,(congrArg (fibreEquiv u M q c p l a hp n) hy).trans (commutes u M q c p l a hp k n x).symm⟩

variable [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (b : Atlas B) (hf : ProperSupport f M) (hM : Coherent R M)

include a hp b hf hM

theorem finite_test (n : ℕ) :
    ∃ r : ℕ, ∀ k ≥ r, ∀ q : ℕ,
      (restrictions u M q c p l k n).range = extendable u M q c p l n ∧
      extendable u M q c p l n = (change u M q c p l a hp n).range := by
  obtain ⟨j,hj,e⟩ := estimate u M c p a b hf hM l n
  refine ⟨j-n,fun k hk q => ?_⟩
  have he := range_equal u M q c p l a hp (k := k) (n := n)
    (e.deeper (mixed_le l (by omega)))
  have hl := range_le u M q c p l a hp n
  have hs := extendable_le u M q c p l k n
  exact ⟨le_antisymm (he.le.trans hl) hs,le_antisymm (hs.trans he.le) hl⟩

theorem all_orders (n : ℕ) (x : onLevel u M q c p l n) :
    (∃ y : sections u M q c p l, y.val n = x) ↔ x ∈ (change u M q c p l a hp n).range := by
  obtain ⟨r,hr⟩ := finite_test u M c p l a hp b hf hM n
  rw [← (hr r le_rfl q).2]
  rfl

end Oka.Grauert.Adic
