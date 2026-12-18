module

public import Oka.FlatGermOpen

/-! For a translated complex we may test a presentation on either choice of the local ring. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable {R S : Type} [CommRing R] [CommRing S] {C : Cochains R} {F : Cochains S}
variable {φ : R ≃+* S} {n m : ℕ}

theorem Translation.equations (e : Translation φ C F) (i : ℕ)
    {b : Fin n → R} {a : Fin m → Fin n → R}
    {z : Fin n → S} {w : Fin m → Fin n → S}
    (hv : ∀ j, φ.symm (z j) = b j)
    (hw : ∀ k j, φ.symm (w k j) = a k j)
    (h : Equational (F.X i) z w) : Equational (C.X i) b a := by
  refine h.transfer φ.symm (e.atTerm i).symm ?_ hv hw
  intro s x
  apply (e.atTerm i).injective
  rw [AddEquiv.apply_symm_apply,e.smul,RingEquiv.apply_symm_apply,AddEquiv.apply_symm_apply]
end Oka.Grauert.Perfect
