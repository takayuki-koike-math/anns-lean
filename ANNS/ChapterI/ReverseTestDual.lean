module

public import ANNS.ChapterI.NonnegativeCohomologyMaps
public import ANNS.ChapterI.DualHomologyField
public import ANNS.ChapterI.GeometricCurrentSigns

/-! # Complementary degrees in the algebraic dual of a bounded test complex

In geometric degree p the dual acts on tests of degree n-p. Above dimension
it acts on the zero space of tests in degree n+1. The differential is the
signed transpose, with precisely the sign of the integration map.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace ANNS.ReverseTestDual

variable (n : ℕ)

def index (p : ℕ) : ℕ := if p ≤ n then n-p else n+1

theorem index_eq (p q : ℕ) (h : p+q=n) : index n p=q := by
  unfold index
  split <;> omega

variable (C : ℕ → Type*) [∀ j, AddCommGroup (C j)] [∀ j, Module ℂ (C j)]

abbrev Space (p : ℕ) := Module.Dual ℂ (C (index n p))

def atDegree (p q : ℕ) (h : p+q=n) : Space n C p ≃ₗ[ℂ] Module.Dual ℂ (C q) := by
  rw [← index_eq n p q h]

theorem space_above (htop : Subsingleton (C (n+1))) (p : ℕ) (hp : n < p) :
    Subsingleton (Space n C p) := by
  unfold Space
  rw [show index n p=n+1 by simp [index, Nat.not_le.mpr hp]]
  infer_instance

variable {C} (δ : ∀ q, C q →ₗ[ℂ] C (q+1)) (hδ : ∀ q x, δ (q+1) (δ q x)=0)

def d (p : ℕ) : Space n C p →ₗ[ℂ] Space n C (p+1) :=
  if hp : p < n then
    let q := n-(p+1)
    (atDegree n C (p+1) q (by dsimp [q]; omega)).symm.toLinearMap.comp
      ((CurrentSigns.sign n q • (δ q).dualMap).comp
        (atDegree n C p (q+1) (by dsimp [q]; omega)).toLinearMap)
  else 0

theorem d_atDegree (p q : ℕ) (h : p+q+1=n) (T : Space n C p) :
    atDegree n C (p+1) q (by omega) (d n δ p T)=
      CurrentSigns.sign n q • (atDegree n C p (q+1) (by omega) T).comp (δ q) := by
  have hq : q=n-(p+1) := by omega
  subst q
  rw [d, dite_eq_left (show p<n by omega)]
  exact LinearEquiv.apply_symm_apply _ _

theorem d_eq_zero (p : ℕ) (hp : n ≤ p) : d n δ p=0 := by
  rw [d, dite_eq_right (Nat.not_lt.mpr hp)]

include hδ in
theorem d_square (p : ℕ) (T : Space n C p) : d n δ (p+1) (d n δ p T)=0 := by
  by_cases hp : p+1 < n
  · let q := n-(p+2)
    have h : p+1+q+1=n := by dsimp [q]; omega
    apply (atDegree n C (p+1+1) q (by omega)).injective
    rw [d_atDegree n δ (p+1) q h, d_atDegree n δ p (q+1) (by omega), map_zero]
    apply LinearMap.ext
    intro x
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, hδ, map_zero, smul_zero,
      LinearMap.zero_apply]
  · rw [d_eq_zero n δ _ (by omega), LinearMap.zero_apply]

theorem cycle_iff_succ (p q : ℕ) (h : p+(q+1)=n) (T : Space n C p) :
    d n δ p T=0 ↔ ∀ x, atDegree n C p (q+1) h T (δ q x)=0 := by
  rw [← (atDegree n C (p+1) q (by omega)).injective.eq_iff, d_atDegree n δ p q (by omega),
    map_zero, smul_eq_zero, or_iff_right (CurrentSigns.sign_ne_zero n q)]
  exact LinearMap.ext_iff

end ANNS.ReverseTestDual
