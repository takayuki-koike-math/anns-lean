module

public import Oka.LiftKernelCancel
public import Oka.FrameCohomology

/-! A class map commuting with a scalar detects cancellation on cohomology. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable {R : Type} [CommRing R] {I J K L : Type}
variable {C E : Cochains R} {j : ℕ} {P : Ideal R} {t : R}
variable {A : (I → R) →ₗ[R] (J → R)} {B : (J → R) →ₗ[R] (K → R)}
variable {l : List R}

theorem Classes.regularity {k T : Type} [Field k] [AddCommGroup T] [Module k T]
    {c : k →+* R} (h : Classes C j c T) (a : T →ₗ[k] T)
    (comm : ∀ x, h.cl (t • x) = a (h.cl x)) : Cancels C j t ↔ Function.Injective a := by
  rw [injective_iff_map_eq_zero]
  constructor
  · intro l y hy
    obtain ⟨x,rfl⟩ := h.onto y
    rw [← comm,h.exact] at hy
    exact (h.exact x).mpr (l x.val x.property hy)
  · intro e x hx v
    let b : (C.d (j+1)).ker := ⟨x,hx⟩
    apply (h.exact b).mp
    apply e
    rw [← comm,h.exact]
    exact v
end Oka.Grauert.Perfect
