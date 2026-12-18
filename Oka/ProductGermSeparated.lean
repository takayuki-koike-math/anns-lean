module

public import Oka.ProductGermExtension
public import Oka.JetKrull

/-! Uniqueness of maps out of the product into a Noetherian local ring by vertical separation. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ProductGerm
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing Normalize AnalyticGerm Cartesian
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable (a : Atlas A) (b : Atlas B) {x : X} {y : Y}
variable {I J : Type} {f : X → ℂ} {g : Y → ℂ} {H : X × Y → ℂ}

variable {C : Type} [CommRing C]

theorem congruent (θ φ : P a b x y →+* C)
    (l : ∀ r, θ (fst a b x y r) = φ (fst a b x y r))
    (r : ∀ s, θ (snd a b x y s) = φ (snd a b x y s))
    (J : Ideal C) (k : (maximalAt B y).map (θ.comp (snd a b x y)) ≤ J)
    (n : ℕ) (s : P a b x y) : θ s - φ s ∈ J ^ n := by
  let q := Ideal.Quotient.mk (J ^ n)
  apply Ideal.Quotient.eq.mp
  have t : q.comp θ = q.comp φ := by
    refine ext a b (n := n) _ _
      (fun s => congrArg q (l s)) (fun t => congrArg q (r t)) ?_
    have e : (maximalAt B y ^ n).map (θ.comp (snd a b x y)) ≤ J ^ n := by
      rw [Ideal.map_pow]
      exact Ideal.pow_right_mono k n
    exact fun _ h => Ideal.Quotient.eq_zero_iff_mem.mpr (e (Ideal.mem_map_of_mem _ h))
  exact DFunLike.congr_fun t s

theorem ext_local [IsNoetherianRing C] [IsLocalRing C] (θ φ : P a b x y →+* C)
    (l : ∀ r, θ (fst a b x y r) = φ (fst a b x y r))
    (r : ∀ s, θ (snd a b x y s) = φ (snd a b x y s))
    (J : Ideal C) (hj : J ≠ ⊤)
    (k : (maximalAt B y).map (θ.comp (snd a b x y)) ≤ J) : θ = φ := by
  apply RingHom.ext
  intro s
  apply sub_eq_zero.mp
  change θ s - φ s ∈ (⊥ : Ideal C)
  rw [← Ideal.iInf_pow_eq_bot_of_isLocalRing J hj,Ideal.mem_iInf]
  exact fun n => congruent a b θ φ l r J k n s
end Oka.Grauert.ProductGerm
