module

public import ANNS.ChapterIII.OhsawaPositivePatch

/-! # ANNS III.2.192. The sum over all but one direction after a positive scalar and a semipositive error. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2120000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Ohsawa.Hartogs

set_option maxRecDepth 4500
set_option backward.defeqAttrib.useBackward true
open ComplexTangent ComplexGeometry Filter Set Function
open OneOne Hypersurface Defining Jet Plurisubharmonic Plurisubharmonic.Chain
open HolBundle HolBundle.Presentation Hodge
open scoped ContDiff Manifold Topology ComplexOrder ComplexConjugate Matrix
variable {n : ℕ} {X : Type} [TopologicalSpace X] {A : Atlas X} {b : A.Pure n}
variable {G M N : OneOne.Mat n} (g : Fundamental.Metric b)
variable {x : X} {ψ φ : X → ℝ} {t q : ℝ} {K : Set X}
variable {f : H n → ℝ} {z v : H n} {r a c : ℝ}
open Nemirovski
variable {Ω : Opens X} {ρ σ : X → ℝ} {y : X} {a : OpenPartialHomeomorph X (H n)}
local notation "∂₀" Ω:arg => frontier (Ω : Set X)
open Atlas Atlas.Pure
variable {j : OpenPartialHomeomorph X (H n)}
open Serre
local notation "𝒪ₚ" b:arg Ω:arg => Atlas.open_pure b Ω
variable {τ : ℝ}
open scoped Bundle InnerProductSpace
set_option synthInstance.maxSize 65536
open Bidegree.FiberHodge
variable {m : Fundamental.Metric b} {D : H n →ₗ[ℂ] ℂ}
variable {w : H n} {s : H 2}

theorem high_index (d : Coframe G N) (h : HighSums G M)
    (p : 0 < t) (u : ∀ v, t * Q M v ≤ Q N v) (i : Fin n) :
    ∃ j, j ≠ i ∧ t*(1/2-allowance n) < d.γ j := by
  let F : H n →ₗ[ℂ] ℂ := (LinearMap.proj i).comp (Matrix.mulVecLin d.B⁻¹)
  obtain ⟨v,m,e⟩ := h.2 F
  have l : t*(1/2-allowance n) * Q G v < Q N v := by
    rw [mul_assoc]
    exact (mul_lt_mul_of_pos_left e p).trans_le (u v)
  obtain ⟨j,a,b⟩ := above_eigen d l
  exact ⟨j,fun l => b (l.symm ▸ (show (d.B⁻¹ *ᵥ v) i = 0 from m)),a⟩

theorem high_sum {k : ℕ} (d : Coframe G N) (h : HighSums G M) (p : 0 < t)
    (u : ∀ v, t * Q M v ≤ Q N v) (s : n = k+1) :
    t/4 ≤ firstSum d.γ (show k ≤ n by omega) := by
  subst n
  obtain ⟨j,m,l⟩ := high_index d h p u (Fin.last k)
  have v : j.val < k := lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt)
    (fun e => m (Fin.ext e))
  let e := allowance (k+1)
  have e0 := allowance_pos (k+1)
  have a (w : H (k+1)) : -(t*(2*e))*Q G w ≤ Q N w := by
    unfold e
    linarith only [mul_le_mul_of_nonneg_left (h.1 w) p.le,u w]
  let r := show k ≤ k+1 by omega
  let γ (z : Fin k) := d.γ (z.castLE r)
  have i : t*(1/2-e) ≤ γ ⟨j.val,v⟩ := l.le
  have k' := sum_gap (show 0 ≤ t*(2*e) from mul_nonneg p.le
    (mul_nonneg (by norm_num) e0.le)) (γ:=γ) (fun i => lower_eigen d a _)
    (Finset.mem_univ _) i
  have b := allowance_total (k+1)
  rw [Nat.cast_add,Nat.cast_one] at b
  change t/4 ≤ ∑ j, γ j
  unfold e at k'
  linarith only [k',mul_le_mul_of_nonneg_left b p.le,mul_pos p e0]

end ANNS.ChapterIII.Ohsawa.Hartogs
