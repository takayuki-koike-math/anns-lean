module

public import ANNSUedaBridge.FormalIVLayers

/-! # ANNS IV.2.14. Diagonal completeness and images of the filtration -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

namespace Layers
variable {A : ℕ → Type*} [∀ n, CommRing (A n)] (D : Layers A)

/-- Order of vanishing measured using the projections. -/
def F : ℕ → Ideal D.B
  | 0 => ⊤
  | n+1 => RingHom.ker (D.ev n)

theorem mem_succ {x : D.B} {n : ℕ} : x ∈ D.F (n+1) ↔ D.ev n x = 0 :=
  Iff.rfl

theorem vanishes {x : D.B} {i j : ℕ} (h : i ≤ j) (hx : D.ev j x = 0) : D.ev i x = 0 :=
  (D.compat h x).symm.trans (by rw [hx,map_zero])

theorem reversed : Antitone D.F := by
  intro i j hij
  cases i with
  | zero => exact le_top
  | succ i =>
    cases j with
    | zero => omega
    | succ j => exact fun _ hx => D.vanishes (Nat.le_of_succ_le_succ hij) hx

theorem separated (x : D.B) (hx : ∀ n, x ∈ D.F n) : x = 0 :=
  D.ext fun n => (D.mem_succ.mp (hx (n+1))).trans (map_zero _).symm

/-- The diagonal of a Cauchy sequence is compatible in every finite stage. -/
theorem diagonal (a : ℕ → D.B) (ha : ∀ i j, i ≤ j → a i - a j ∈ D.F i) :
    ∃ x : D.B, ∀ n, a n - x ∈ D.F n := by
  let x (n : ℕ) := D.ev n (a (n+1))
  have hx {i j : ℕ} (h : i ≤ j) : D.res h (x j) = x i := by
    have e := D.mem_succ.mp (ha _ _ (Nat.succ_le_succ h))
    rw [map_sub,sub_eq_zero] at e
    exact (D.compat h _).trans e.symm
  refine ⟨⟨x,hx⟩,?_⟩
  rintro (_|n)
  · exact Submodule.mem_top
  · rw [D.mem_succ,map_sub,sub_eq_zero]
    rfl

def order : Filtration D.B where
  F := D.F
  zero := rfl
  mono := D.reversed
  sep := D.separated
  complete := D.diagonal

theorem preimage {i n : ℕ} (h : i ≤ n) :
    D.F (i+1) = (D.b n ^ (i+1)).comap (D.ev n) := by
  rw [b, ← D.ker h]
  ext x
  change D.ev i x = 0 ↔ D.res h (D.ev n x) = 0
  rw [D.compat]

theorem image (n m : ℕ) : (D.F m).map (D.ev n) = D.b n ^ m := by
  cases m with
  | zero => rw [F, Ideal.map_top,pow_zero,Ideal.one_eq_top]
  | succ i =>
    by_cases h : i ≤ n
    · rw [D.preimage h,Ideal.map_comap_of_surjective _ (D.ev_surjective n)]
    · have k : n+1 ≤ i+1 := by omega
      have z : D.b n ^ (i+1) = ⊥ :=
        eq_bot_iff.mpr ((Ideal.pow_le_pow_right k).trans (D.nil n).le)
      rw [z,Ideal.map_eq_bot_iff_le_ker]
      exact D.reversed k

theorem image_one (n : ℕ) : (D.F 1).map (D.ev n) = D.b n := by
  rw [D.image,pow_one]

end Layers

end ANNS.ChapterIV.SteinLimit
