module

public import ANNS.ChapterI.FiniteProductCovering
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.Product

/-! # ANNS I.7.7: the torus, its real universal covering, and its fundamental group -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function CategoryTheory

namespace ANNS.AlgebraicTopology

variable {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]

/-- The fundamental group of a product is the product of the fundamental groups. -/
def pi1Product (x : ∀ i, X i) : Pi1 (∀ i, X i) x ≃* (∀ i, Pi1 (X i) (x i)) where
  toFun a i := induced ⟨fun z ↦ z i, continuous_apply i⟩ x a
  invFun a := MulOpposite.op (.of (Path.Homotopic.pi (fun i ↦ (a i).unop.asHom)))
  left_inv a := by
    apply MulOpposite.unop_injective
    apply End.ext
    exact Path.Homotopic.pi_proj a.unop.asHom
  right_inv a := by
    funext i
    apply MulOpposite.unop_injective
    apply End.ext
    exact Path.Homotopic.proj_pi i (fun j ↦ (a j).unop.asHom)
  map_mul' a b := by
    funext i
    exact (induced ⟨fun z ↦ z i, continuous_apply i⟩ x).map_mul a b

/-- Multiplicative notation for an additive product agrees with pointwise notation. -/
def multiplicativePiInt (ι : Type*) : (ι → Multiplicative ℤ) ≃* Multiplicative (ι → ℤ) where
  toFun a := Multiplicative.ofAdd (fun i ↦ (a i).toAdd)
  invFun a i := Multiplicative.ofAdd (a.toAdd i)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- The actual n-dimensional torus of unit complex numbers. -/
abbrev Torus (n : ℕ) := Fin n → Circle

/-- The actual coordinatewise normalized exponential in I.7.7. -/
def torusCover (n : ℕ) (x : Fin n → ℝ) : Torus n := fun i ↦ circleCover (x i)

theorem torusCover_covering (n : ℕ) : IsCoveringMap (torusCover n) :=
  isCoveringMap_pi (fun _ ↦ circleCover) (fun _ ↦ circleCover_covering)

theorem torusCover_surjective (n : ℕ) : Surjective (torusCover n) := by
  intro y
  choose x hx using fun i ↦ circleCover_surjective (y i)
  exact ⟨x, funext hx⟩

/-- The real covering space is simply connected, hence this is a universal covering. -/
theorem torusCover_simplyConnected (n : ℕ) : SimplyConnectedSpace (Fin n → ℝ) := inferInstance

/-- I.7.7: the fundamental group of the actual torus is the additive group Z^n. -/
def torusWindingIso (n : ℕ) : Pi1 (Torus n) (fun _ ↦ 1) ≃* Multiplicative (Fin n → ℤ) :=
  (pi1Product (fun _ : Fin n ↦ (1 : Circle))).trans
    ((MulEquiv.piCongrRight (fun _ ↦ windingIso)).trans (multiplicativePiInt (Fin n)))

end ANNS.AlgebraicTopology
