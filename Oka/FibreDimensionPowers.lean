module

public import Oka.FibreDimensionGerm

/-! Successive infinitesimal neighbourhoods detect failure of a germ inclusion, by Nakayama's lemma. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.FibreDimension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf AnalyticSpace StalkRing RegularSequence
variable {X Y Z : AnalyticSpace} {I J : Type} [Fintype I] [Fintype J]
variable {W : AnalyticSpace} {x : X} {y : Y} {z : Z} {w : W}
variable {k n d m : ℕ} {P Q : ClosedIdeal X} {f : X ⟶ Y}

def neighbourhood (P : ClosedIdeal X) (n : ℕ) : ClosedIdeal X :=
  ⟨IdealFamily.power X.T P.ideal (n+1),P.finite.pow X.T _⟩

theorem neighbourhood_ideal (P : ClosedIdeal X) (n : ℕ) (x : X) :
    (neighbourhood P n).ideal x = P.ideal x ^ (n+1) := rfl

theorem neighbourhood_locus (P : ClosedIdeal X) (n : ℕ) :
    (neighbourhood P n).locus = P.locus :=
  IdealFamily.zeros_power X.T P.ideal (Nat.succ_pos _)

theorem power_step {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {I J : Ideal R} (p : I ≠ ⊤) (n : ℕ) :
    J ⊔ I ^ n ≤ J ⊔ I ^ (n+1) ↔ I ^ n ≤ J := by
  refine ⟨fun t => ?_,fun h => sup_le le_sup_left (h.trans le_sup_left)⟩
  have l : I ≤ Ring.jacobson R := by
    rw [← Ideal.jacobson_bot,IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top]
    exact IsLocalRing.le_maximalIdeal p
  apply Submodule.le_of_le_smul_of_le_jacobson (N' := (I ^ n : Ideal R)) (IsNoetherian.noetherian _) l
  rw [Ideal.smul_eq_mul,← pow_succ']
  exact le_sup_right.trans t

def step (P Q : ClosedIdeal X) (x : X) (n : ℕ) : Ideal (X.LocalRing x) :=
  Q.ideal x ⊔ P.ideal x ^ (n+1)

theorem step_anti (P Q : ClosedIdeal X) (x : X) : Antitone (step P Q x) :=
  fun _ _ t => sup_le_sup_left (Ideal.pow_le_pow_right (Nat.succ_le_succ t)) _

theorem strict_iff (h : x ∈ P.locus) :
    StrictAnti (step P Q x) ↔ ¬ (∀ᶠ z in 𝓝 x, z ∈ Q.locus → z ∈ P.locus) := by
  let _ := StalkRing.noetherian X.T X.atlas x
  rw [exponent_iff]
  constructor
  · rintro s ⟨i,t⟩
    exact (s (Nat.lt_succ_self i)).not_ge ((power_step (J := Q.ideal x) h (i+1)).mpr t)
  intro t
  apply strictAnti_nat_of_succ_lt
  intro i
  refine lt_of_le_not_ge (step_anti P Q x (Nat.le_succ i)) ?_
  exact fun e => t ⟨i,(power_step (J := Q.ideal x) h (i+1)).mp e⟩
end Oka.Grauert.AnalyticSpace.FibreDimension
