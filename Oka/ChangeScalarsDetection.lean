module

public import Oka.ChangeScalarsResidue

/-! A split epimorphism with kernel zero modulo a Jacobson ideal is injective. The source need only be finite. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ChangeScalars
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open IsLocalRing TensorProduct
variable {R S : Type} [CommRing R] [CommRing S]
variable {M N P Q : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] [AddCommGroup Q]
variable [Module R M] [Module S N] [Module R P] [Module S Q]
variable {φ : R →+* S} (v : M →ₛₗ[φ] N)
open scoped TensorProduct

variable (J : Ideal S) (hj : J ≤ Ring.jacobson S)

include hj in
theorem onto [Module.Finite S N] (h : ∀ y : N, ∃ x, y - v x ∈ J • (⊤ : Submodule S N)) :
    let _ := φ.toAlgebra
    Function.Surjective (extend v) := by
  let _ := φ.toAlgebra
  apply LinearMap.range_eq_top.mp
  apply top_unique
  apply Submodule.le_of_le_smul_of_le_jacobson Module.Finite.fg_top hj
  intro y _
  obtain ⟨x,hx⟩ := h y
  exact Submodule.mem_sup.mpr ⟨v x,⟨_,on_unit v x⟩,_,hx,add_sub_cancel _ _⟩

include hj in
theorem projective [Module.Finite S Q] [Module.Projective S N] (u : Q →ₗ[S] N)
    (hu : Function.Surjective u) (hk : ∀ x, u x = 0 → x ∈ J • (⊤ : Submodule S Q)) :
    Function.Injective u := by
  obtain ⟨g,hg⟩ := Module.projective_lifting_property u (LinearMap.id : N →ₗ[S] N) hu
  let e := LinearMap.id - g.comp u
  have kill (x : Q) : u (e x) = 0 := by
    change u (x - g (u x)) = 0
    rw [map_sub,show u (g (u x)) = u x from DFunLike.congr_fun hg (u x),sub_self]
  have fix (x : Q) (h : u x = 0) : e x = x := by
    change x - g (u x) = x
    rw [h,map_zero,sub_zero]
  have fg : e.range.FG := by
    rw [← Submodule.map_top]
    exact Module.Finite.fg_top.map e
  have z : e.range ≤ ⊥ := by
    apply Submodule.le_of_le_smul_of_le_jacobson fg hj
    rw [bot_sup_eq]
    rintro _ ⟨x,rfl⟩
    have t := Submodule.mem_map_of_mem (f := e) (hk _ (kill x))
    rw [Submodule.map_smul'',Submodule.map_top,fix _ (kill x)] at t
    exact t
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm _ bot_le
  exact fun x h => z ⟨x,fix x h⟩
end Oka.Grauert.ChangeScalars
