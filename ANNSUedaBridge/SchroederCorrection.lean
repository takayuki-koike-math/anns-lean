module

public import ANNSUedaBridge.SchroederFormalSeries

/-! # ANNS IV.8.11. The normalized scalar change and the obstruction space (319)–(320) -/

@[expose] public section
noncomputable section
open Set Function Filter Asymptotics
open scoped Topology Classical
open ANNS.ChapterIII.Dynamics.Schroeder
namespace ANNS.ChapterIV.Conjugacy

set_option maxHeartbeats 1050000
set_option Elab.async false

variable {n : ℕ} {l r a b c : ℂ}

/-- Under the basis w^n, source transport acts by multiplication by l^(n-1). -/
def transport (l : ℂ) (n : ℕ) : ℂ →ₗ[ℂ] ℂ :=
  (l^(n - 1)) • LinearMap.id

/-- The value on the generator of the coboundary of a correction. -/
def delta (l : ℂ) (n : ℕ) : ℂ →ₗ[ℂ] ℂ :=
  transport l n - LinearMap.id

theorem transport_apply (l : ℂ) (n : ℕ) (b : ℂ) :
    transport l n b = l^(n - 1) * b := rfl

theorem delta_apply (l : ℂ) (n : ℕ) (b : ℂ) :
    delta l n b = (l^(n - 1) - 1) * b := by
  change l^(n - 1) * b - b = _
  ring

/-- Formula (320). The quotient uses the range of the actual linear map. -/
abbrev H1 (l : ℂ) (n : ℕ) := ℂ ⧸ LinearMap.range (delta l n)

/-- Class of the discrepancy, with the factor 1/l from the inverse comparison. -/
def obstruction (l : ℂ) (n : ℕ) (r : ℂ) : H1 l n :=
  (LinearMap.range (delta l n)).mkQ (r / l)

theorem factor (hn : 2 ≤ n) (l : ℂ) :
    l^n - l = (l^(n - 1) - 1) * l := by
  rw [sub_mul, one_mul, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]

theorem normalized_change (hn : 2 ≤ n) (hl : l ≠ 0) (r b : ℂ) :
    (r - (l^n - l) * b) / l = r / l - delta l n b := by
  rw [delta_apply, factor hn]
  field_simp

theorem obstruction_change (hn : 2 ≤ n) (hl : l ≠ 0) (r b : ℂ) :
    obstruction l n (r - (l^n - l) * b) = obstruction l n r := by
  have hz : (LinearMap.range (delta l n)).mkQ (delta l n b) = 0 := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨b, rfl⟩
  unfold obstruction
  rw [normalized_change hn hl, map_sub, hz, sub_zero]

theorem correction_eq (hn : 2 ≤ n) (hl : l ≠ 0) :
    delta l n b = r / l ↔ (l^n - l) * b = r := by
  rw [eq_div_iff hl, delta_apply, factor hn, mul_right_comm]

theorem obstruction_zero_iff (hn : 2 ≤ n) (hl : l ≠ 0) :
    obstruction l n r = 0 ↔ ∃ b : ℂ, (l^n - l) * b = r := by
  rw [obstruction, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
  exact exists_congr fun _ => correction_eq hn hl

theorem correction_iff_sub_mem (hn : 2 ≤ n) (hl : l ≠ 0)
    (ha : (l^n - l) * a = r) :
    (l^n - l) * b = r ↔ b - a ∈ LinearMap.ker (delta l n) := by
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero, (correction_eq hn hl).mpr ha,
    correction_eq hn hl]

theorem correction_iff_nonresonant (hn : 2 ≤ n) (hl : l ≠ 0)
    (h : l^(n-1) ≠ 1) : (l^n - l) * b = r ↔ b = r / (l^n - l) := by
  have u : l^n - l ≠ 0 := by
    rw [factor hn]
    exact mul_ne_zero (sub_ne_zero.mpr h) hl
  rw [eq_div_iff u, mul_comm]

theorem correction_iff_resonant (hn : 2 ≤ n) (h : l^(n-1) = 1) :
    (l^n - l) * b = r ↔ r = 0 := by
  rw [factor hn, h, sub_self, zero_mul, zero_mul, eq_comm]

end ANNS.ChapterIV.Conjugacy
