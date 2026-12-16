module

public import Oka.AdicTopChange
public import Oka.AdicFibreSupport

/-! For isolated common zeros the top comparison is an isomorphism at each level, and every class lifts from a germ. -/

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

variable (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y) {Z : Set X}


variable [T2Space X] [T1Space Y] (a : Atlas A) (l : List (Coeff S ⊤))
variable (hp : Only D l p) (ht : Upper u q p Z) (hZ : moduleSupport M ⊆ Z) (hM : Coherent R M)

include ht hZ hM

theorem top_change (n : ℕ) : Function.Bijective (change u M q c p l a hp n) :=
  (fibreEquiv u M q c p l a hp n).bijective.comp (top_compare u q c p ht hZ hM _)

include a hp in
theorem top_restriction (k n : ℕ) : Function.Surjective (restrictions u M q c p l k n) := by
  intro x
  obtain ⟨x,rfl⟩ := (top_change u q c p a l hp ht hZ hM n).2 x
  obtain ⟨y,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  refine ⟨change u M q c p l a hp (k+n) (Submodule.Quotient.mk y),?_⟩
  rw [change_mk,change_mk,commutes]
  exact congrArg (fibreEquiv u M q c p l a hp n) (step_toCut u q c p
    (mixed_le l (Nat.le_add_left n k)) y)

variable (b : Atlas B) (hz : Vanishes D l p)
include a hp b hz

theorem top_detects (he : Coherent S (Parameter.image u M q)) (n : ℕ) :
    Subsingleton (onLevel u M q c p l (n+1)) ↔ p ∉ moduleSupport (Parameter.image u M q) := by
  rw [← residue_detects D c p b he (vanish_powers D p hz n)]
  let i := LinearEquiv.ofBijective _ (top_change u q c p a l hp ht hZ hM (n+1))
  exact ⟨fun h => ⟨fun _ _ => i.injective (h.elim _ _)⟩,
    fun h => ⟨fun _ _ => i.symm.injective (h.elim _ _)⟩⟩
end Oka.Grauert.Adic
