module

public import Oka.SmoothCurveOrder
public import Mathlib.RingTheory.Flat.Tensor

/-! Over any Noetherian local ring with principal maximal ideal, an injective parameter on a module implies flatness. The module need not be finite. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.SmoothCurve
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open IsLocalRing
open scoped TensorProduct
variable {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
variable {t : R} (e : Ideal.span {t} = maximalIdeal R)
variable {M : Type} [AddCommGroup M] [Module R M]

include e in
theorem powers_generate (I : Ideal R) (h : I ≠ ⊥) :
    ∃ k : ℕ, t ^ k ∈ I ∧ ∀ y ∈ I, t ^ k ∣ y := by
  have a (y : R) (hy : y ∈ I) (n : y ≠ 0) : ∃ k : ℕ, t ^ k ∈ I ∧ t ^ k ∣ y := by
    obtain ⟨k,b,hb,rfl⟩ := order e n
    obtain ⟨z,hz⟩ := hb.dvd (a := (1 : R))
    exact ⟨k,by
      have v := I.mul_mem_right z hy
      rwa [mul_assoc,← hz,mul_one] at v, dvd_mul_right _ _⟩
  have p : ∃ k : ℕ, t ^ k ∈ I := by
    obtain ⟨y,hy,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    obtain ⟨k,l,_⟩ := a y hy n
    exact ⟨k,l⟩
  refine ⟨Nat.find p,Nat.find_spec p,fun y hy => ?_⟩
  by_cases n : y = 0
  · rw [n]; exact dvd_zero _
  obtain ⟨k,hk,l⟩ := a y hy n
  exact dvd_trans (pow_dvd_pow t (Nat.find_min' p hk)) l

include e in
theorem flat_of_injective (h : Function.Injective (fun x : M => t • x)) :
    Module.Flat R M := by
  have hi (k : ℕ) : Function.Injective (fun x : M => t ^ k • x) := by
    induction k with
    | zero => simp only [pow_zero,one_smul]; exact Function.injective_id
    | succ k ih =>
      intro x y
      simp only [pow_succ',mul_smul]
      exact fun v => ih (h v)
  apply Module.Flat.iff_lift_lsmul_comp_subtype_injective.mpr
  intro I _
  by_cases b : I = ⊥
  · subst I; exact Function.injective_of_subsingleton _
  obtain ⟨k,hk,hd⟩ := powers_generate e I b
  let r : I := ⟨t ^ k,hk⟩
  have l (x : I ⊗[R] M) : ∃ y : M, r ⊗ₜ[R] y = x := by
    induction x using TensorProduct.inductionOn with
    | tmul x y =>
      obtain ⟨c,hc⟩ := hd x x.property
      have u : c • r = x := Subtype.ext ((mul_comm _ _).trans hc.symm)
      exact ⟨c • y,by rw [← TensorProduct.smul_tmul,u]⟩
    | add _ _ u v =>
      obtain ⟨y,rfl⟩ := u
      obtain ⟨z,rfl⟩ := v
      exact ⟨y+z,TensorProduct.tmul_add _ _ _⟩
  intro x y
  obtain ⟨a,rfl⟩ := l x
  obtain ⟨b,rfl⟩ := l y
  intro v
  exact congrArg (fun s : M => r ⊗ₜ[R] s) (hi k v)
end Oka.Grauert.SmoothCurve
