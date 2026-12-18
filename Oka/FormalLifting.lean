module

public import Oka.FormalSystem

/-! Uniform stabilization of the images from higher order neighbourhoods, and lifting compatible families. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Parameter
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
variable (M) (z : Coeff S ⊤) (q : ℕ)
open ComplexStalk
variable (c : ℂ →+* Coeff S ⊤) (p : Y)


variable (h : Regular u M z)

include h in
theorem adic_injective (n : ℕ) : Function.Injective (adicMap u M z q c p n) := by
  have := (shortExact u M (z^n) q (regular_power u M z h n)).mono_f
  exact (ComplexStalk.injective c (sequence u M (z^n) q (regular_power u M z h n)).f p).comp
    (quotientEquiv c p _).injective

variable (b : Atlas B) (ht : (image u M (q+1)).IsFiniteType)

include b ht h in
theorem obstruction_zero :
    ∃ k, ∀ (n : ℕ) (x : G c (image u (fibre u M (z^(k+n))) q) p),
      morph c p (connecting u M (z^n) q (regular_power u M z h n))
        (images u M z q c p k n x) = 0 := by
  obtain ⟨k,hk⟩ := stable c D b p z ht
  refine ⟨k,fun n x => ?_⟩
  rw [images,← ComplexStalk.comp,
    transition_connecting u (pow_add z k n) q (regular_power u M z h (k+n)),
    ComplexStalk.comp]
  exact hk (k+n) _ (zero_morph c (right_exact u M _ q (regular_power u M z h (k+n))).zero x)

include b ht h in
theorem lift_from_higher :
    ∃ k, ∀ (n : ℕ) (x : G c (image u (fibre u M (z^(k+n))) q) p),
      ∃ y, adicMap u M z q c p n y = images u M z q c p k n x := by
  obtain ⟨k,hk⟩ := obstruction_zero u M z q c p h b ht
  refine ⟨k,fun n x => ?_⟩
  have w := middle_exact u M (z^n) q (regular_power u M z h n)
  obtain ⟨y,hy⟩ := (ComplexStalk.exact c p w.exact _).mp (hk n x)
  exact ⟨Submodule.Quotient.mk y,(adicMap_mk u M z q c p n y).trans hy⟩

include h b ht in
theorem formal_bijective : Function.Bijective (formalMap u M z q c p) := by
  apply Tower.bijective _ _ (adic_injective u M z q c p h)
  intro y n
  obtain ⟨k,hk⟩ := lift_from_higher u M z q c p h b ht
  obtain ⟨x,hx⟩ := hk n (y.val (k+n))
  exact ⟨x,hx.trans (y.property k n)⟩

end Oka.Grauert.Parameter
