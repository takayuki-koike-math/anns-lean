module

public import Oka.PrincipalProCokernel

/-! The transition on the obstruction spaces is multiplication by a power, with kernel the lower torsion layer. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ComplexStalk
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Stein.Thickening Transfer AnalyticSheaf Parameter
variable {Y : Type} [TopologicalSpace Y] {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {I : Type}
variable {B : Functions Y} (D : Thickening S B)
variable (c : ℂ →+* Coeff S ⊤)
variable (M : SheafOfModules.{0} S) (p : Y) (z : Coeff S ⊤)


def raiseKilled (k n : ℕ) : Killed D c M p (z^k) →ₗ[ℂ] Killed D c M p (z^(k+n)) :=
  Submodule.inclusion (by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    rw [pow_add,scale_mul,hx,map_zero])

def lowerKilled (k n : ℕ) : Killed D c M p (z^(k+n)) →ₗ[ℂ] Killed D c M p (z^n) :=
  ((scale D c M p (z^k)).comp (scale D c M p (z^(k+n))).ker.subtype).codRestrict _
    (fun x => by
      obtain ⟨x,hx⟩ := x
      rw [LinearMap.mem_ker,pow_add,scale_mul] at hx
      exact hx)

theorem raise_inj (k n : ℕ) : Function.Injective (raiseKilled D c M p z k n) :=
  fun _ _ h => Subtype.ext (congrArg (fun y : Killed D c M p (z^(k+n)) => y.val) h)

theorem killed_exact (k n : ℕ) :
    Function.Exact (raiseKilled D c M p z k n) (lowerKilled D c M p z k n) := by
  intro x
  constructor
  · intro h
    exact ⟨⟨x.val,congrArg Subtype.val h⟩,rfl⟩
  · rintro ⟨x,rfl⟩
    exact Subtype.ext (LinearMap.mem_ker.mp x.property)

theorem lower_val (k n : ℕ) (x : Killed D c M p (z^(k+n))) :
    (lowerKilled D c M p z k n x).val = scale D c M p (z^k) x.val := rfl

theorem lower_zero (k n : ℕ) (h : Principal.Stops D c M p z k) :
    lowerKilled D c M p z k n = 0 := by
  refine LinearMap.ext fun x => Subtype.ext ?_
  exact h _ _ (LinearMap.mem_ker.mp x.property)

end Oka.Grauert.ComplexStalk
