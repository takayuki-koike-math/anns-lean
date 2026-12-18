module

public import Oka.HilbertSamuelSandwich
public import Oka.HilbertSamuelAdditivity

/-! Equality of the coefficient in any common upper degree for a short exact sequence. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.HilbertSamuel
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 240000
variable {R V W U T : Type} [CommRing R] [Module ℂ R]
variable [AddCommGroup V] [Module R V] [Module ℂ V] [IsScalarTower ℂ R V]
variable [AddCommGroup W] [Module R W] [Module ℂ W] [IsScalarTower ℂ R W]
variable [AddCommGroup U] [Module R U] [Module ℂ U] [IsScalarTower ℂ R U]
variable [AddCommGroup T] [Module R T] [Module ℂ T] [IsScalarTower ℂ R T]
variable {I J : Ideal R} {d k n : ℕ}

variable [IsNoetherianRing R] [Module.Finite R W]
variable {f : V →ₗ[R] W} {g : W →ₗ[R] U}

theorem subquotient_degree (h : FiniteBlocks I W) (t : FiniteBlocks I T)
    (f : V →ₗ[R] W) {p : V →ₗ[R] T} (l : f.ker ≤ p.ker) (s : Function.Surjective p) :
    (poly (numbers I T)).natDegree ≤ (poly (numbers I W)).natDegree := by
  obtain ⟨k,e⟩ := subquotient_numbers h f l s
  exact (numbers_law t (IsNoetherian.noetherian _)).shift_le
    (numbers_law h (IsNoetherian.noetherian _)) (e k le_rfl)

theorem quotient_degree_drop (h : FiniteBlocks I W) {e : W →ₗ[R] W}
    (u : Function.Injective e) (z : ∀ x, g (e x) = 0) (s : Function.Surjective g)
    (l : poly (numbers I U) ≠ 0) :
    (poly (numbers I U)).natDegree < (poly (numbers I W)).natDegree := by
  obtain ⟨k,t⟩ := lower_numbers h u z s
  exact strict_degree (numbers_law (h.quotient s) (IsNoetherian.noetherian _))
    (numbers_law h (IsNoetherian.noetherian _)) l (t k le_rfl)

theorem exact_coeff (h : FiniteBlocks I W) (t : FiniteBlocks I V)
    (u : Function.Injective f) (a : Function.Exact f g) (s : Function.Surjective g)
    (v : (poly (numbers I W)).natDegree ≤ d) :
    (poly (numbers I W)).coeff d =
      (poly (numbers I U)).coeff d + (poly (numbers I V)).coeff d := by
  have l := numbers_law h (IsNoetherian.noetherian _)
  have p := numbers_law (h.quotient s) (IsNoetherian.noetherian _)
  have q := numbers_law t (IsNoetherian.noetherian _)
  obtain ⟨k,y⟩ := lower_numbers h u (fun x => (a _).mpr ⟨x,rfl⟩) s
  have b := (p.degree_le l (Eventually.of_forall (show ∀ n, numbers I U n ≤ numbers I W n from
    numbers_surjection h s))).trans v
  have c := (q.shift_le l (k := k) (fun n => (Nat.le_add_left _ _).trans (y k le_rfl n))).trans v
  exact le_antisymm (upper_coefficient l p q v b c (upper_numbers h t a s))
    (lower_coefficient l p q v b c (y k le_rfl))
end Oka.Grauert.HilbertSamuel
