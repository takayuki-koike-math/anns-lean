module

public import Oka.AdicStalkSupport
public import Oka.AdicClosedFibre

/-! A finite test on ordinary fibre cohomology, valid for every higher direct-image stalk simultaneously. -/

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


include a hp in
theorem zero_transition (k n : ℕ) :
    restrictions u M q c p l k n = 0 ↔
      step u q c p M (mixed_le l (Nat.le_add_left n k)) = 0 := by
  have e (x) := commutes u M q c p l a hp k n x
  constructor
  · intro h
    refine LinearMap.ext fun x => (fibreEquiv u M q c p l a hp n).injective ?_
    change fibreEquiv u M q c p l a hp n ((images u M q c p l).arrows k n x) =
      fibreEquiv u M q c p l a hp n 0
    rw [← e,h,LinearMap.zero_apply,map_zero]
  · intro h
    refine LinearMap.ext fun x => ?_
    obtain ⟨x,rfl⟩ := (fibreEquiv u M q c p l a hp (k+n)).surjective x
    have h' : (images u M q c p l).arrows k n = 0 := h
    rw [e,h',LinearMap.zero_apply,map_zero,LinearMap.zero_apply]

variable [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (b : Atlas B) (hf : ProperSupport f M) (hM : Coherent R M)

include a hp b hf hM

theorem uniform_detection (hz : Vanishes D l p) :
    ∃ n ≥ 1, ∃ r : ℕ, ∀ k ≥ r, ∀ q : ℕ,
      restrictions u M q c p l k n = 0 ↔ p ∉ moduleSupport (Parameter.image u M q) := by
  obtain ⟨n,hn,m,hm,e⟩ := detect u M c p l a b hf hM hz
  exact ⟨n,hn,m-n,fun k hk q =>
    (zero_transition u M q c p l a hp k n).trans (e (k+n) (by omega) q (Nat.le_add_left n k))⟩

end Oka.Grauert.Adic
