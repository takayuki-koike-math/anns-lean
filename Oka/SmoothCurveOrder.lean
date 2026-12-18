module

public import Oka.SmoothCurvePoint

/-! An elementary local calculation for a principal maximal ideal using Krull separation. A nonzero germ divides some power of every germ vanishing at the point. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.SmoothCurve
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open IsLocalRing
variable {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
variable {t : R} (e : Ideal.span {t} = maximalIdeal R)

include e

omit [IsNoetherianRing R] in
theorem factor {x : R} {n : ℕ} (h : x ∉ maximalIdeal R ^ n) :
    ∃ (k : ℕ) (a : R), IsUnit a ∧ x = t^k * a := by
  induction n generalizing x with
  | zero => exact (h (by simp)).elim
  | succ n ih =>
    by_cases q : IsUnit x
    · exact ⟨0,x,q,by simp⟩
    have hx : x ∈ Ideal.span {t} := e.symm ▸ (notMem_maximalIdeal.not.mpr q |> not_not.mp)
    obtain ⟨y,rfl⟩ := Ideal.mem_span_singleton.mp hx
    have hy : y ∉ maximalIdeal R ^ n := by
      intro hy
      apply h
      rw [pow_succ']
      exact Ideal.mul_mem_mul (by rw [← e]; exact Ideal.subset_span (mem_singleton _)) hy
    obtain ⟨k,a,r,rfl⟩ := ih hy
    exact ⟨k+1,a,r,by rw [pow_succ',mul_assoc]⟩

theorem order {x : R} (h : x ≠ 0) : ∃ (k : ℕ) (a : R), IsUnit a ∧ x = t^k * a := by
  have g : ∃ n : ℕ, x ∉ maximalIdeal R ^ n := by
    by_contra! l
    have s : x ∈ ⨅ i : ℕ, maximalIdeal R ^ i := by rw [Submodule.mem_iInf]; exact l
    rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal _).ne_top] at s
    exact h s
  obtain ⟨n,hn⟩ := g
  exact factor e hn

theorem power {x z : R} (h : x ≠ 0) (a : z ∈ maximalIdeal R) :
    ∃ k : ℕ, x ∣ z^k := by
  obtain ⟨k,b,hb,rfl⟩ := order e h
  rw [← e,Ideal.mem_span_singleton] at a
  obtain ⟨r,hr⟩ := pow_dvd_pow_of_dvd a k
  obtain ⟨s,rfl⟩ := hb.dvd (a := r)
  exact ⟨k,s,by rw [hr,mul_assoc]⟩
end Oka.Grauert.SmoothCurve
