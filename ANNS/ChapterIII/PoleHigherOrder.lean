module

public import ANNS.ChapterIII.PoleCocycle

/-! # ANNS V.4.6. A branch-free change of defining functions -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.UedaLevi

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
open ANNS ANNS.ChapterII ComplexGeometry ComplexTangent
open Atlas Filter Set
open NormalJet NormalJet.Patches
open scoped Topology ContDiff Manifold ComplexConjugate
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {S : Set X}
    {n m k l : ℕ} {J : Type}
    {x : X} {z : S} {i j : J}
variable (B : IsSubmanifold A S) (P : Patches A S J n)
variable {ρ t a : J → J → X → ℂ}
variable {v : J → S → ℂ} {G : J → X → ℂ}

def improved (m : ℕ) (G : J → X → ℂ) (i : J) (x : X) : ℂ :=
  P.w i x * ratio m (P.w i x) (G i x)

def coefficient (t : J → J → X → ℂ) (m : ℕ) (G : J → X → ℂ)
    (i j : J) (x : X) : ℂ :=
  leading P t m i j x +
    weight t m i j x * ratio m (P.w i x) (leading P t m i j x)^(m+1) * G j x - G i x

/-- The ambient form needed for improvement is a division by a *nonzero
constant*. Hence it never requires compatible choices of roots. -/
def lift (m : ℕ) (v : J → S → ℂ) (i : J) (x : X) : ℂ :=
  v i (P.proj i x) * (m:ℂ)⁻¹

variable {B P}

theorem improved_identity {u v τ d g h : ℂ} (ht : τ ≠ 0)
    (he : τ * v - u = u^(m+1) * d) :
    τ * (v * ratio m v h) - u * ratio m u g =
    u^(m+1) * (d + principal m τ * ratio m u d ^ (m+1) * h - g) := by
  have e : principal m τ * (u * ratio m u d)^(m+1) = τ * v^(m+1) := by
    rw [← ratio_eq he,mul_pow,principal,pow_succ τ]
    field_simp
  rw [mul_pow] at e
  change τ * (v * (1 + v^m * h)) - u * (1 + u^m*g) = _
  rw [pow_succ] at he
  simp only [pow_succ] at e ⊢
  linear_combination he - h * e

theorem lift_good (hv : ∀ i z, z ∈ P.U i → B.atlas.Good (v i) z)
    (m : ℕ) (hi : z ∈ P.U i) :
    A.Good (lift P m v i) z.val :=
  good_mul (P.lift_good B hi (hv i z hi))
    (show A.Good (fun _ => (m:ℂ)⁻¹) z.val from analyticAt_const)

theorem coefficient_good (ht : P.Unitary t) (ho : P.Order t m)
    (hG : ∀ i (z : S), z ∈ P.U i → A.Good (G i) z.val)
    (hi : z ∈ P.U i) (hj : z ∈ P.U j) :
    A.Good (coefficient P t m G i j) z.val := by
  have hd := (leading_spec ho hi hj).1
  exact good_sub (good_add hd (good_mul (good_mul ((unitary ht m).good hi hj)
    (good_pow (ratio_good (P.good_w hi) hd m) (m+1))) (hG _ _ hj))) (hG _ _ hi)

theorem coefficient_zero (hm : 0 < m)
    (hv : ∀ i j z, z ∈ P.U i → z ∈ P.U j →
      weight t m i j z.val * v j z - v i z = edge P t m i j z.val)
    (hi : z ∈ P.U i) (hj : z ∈ P.U j) :
    coefficient P t m (lift P m v) i j z.val = 0 := by
  have e := hv i j z hi hj
  rw [edge_center hm t hi j] at e
  rw [coefficient,P.zero hi,ratio_zero hm,one_pow,lift,lift,P.here hi,P.here hj]
  have hn : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp
  linear_combination e

theorem improved_spec (ht : P.Unitary t) (ho : P.Order t m)
    (G : J → X → ℂ) (hi : z ∈ P.U i) (hj : z ∈ P.U j) :
    ∀ᶠ y in 𝓝 z.val,
      t i j y * improved P m G j y - improved P m G i y =
        P.w i y ^ (m+1) * coefficient P t m G i j y := by
  filter_upwards [ht.inverse_near hi hj,(leading_spec ho hi hj).2] with _ hn he
  exact improved_identity hn he

end ANNS.ChapterIII.UedaLevi
