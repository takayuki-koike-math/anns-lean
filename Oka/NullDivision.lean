module

public import Oka.NullRadical

/-! Ordinary ideal membership and a local combination of holomorphic representatives. The exponent in the radical criterion can be taken positive. -/

@[expose] public section
noncomputable section
namespace Oka.Nullstellensatz
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
open scoped Topology Classical ContDiff
open Set Filter Metric Polynomial HolGerm
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable {J : Type} [Fintype J] {p : V} {g : V → ℂ} (f : J → V → ℂ)
variable (hf : ∀ i, AnalyticAt ℂ (f i) p) (hg : AnalyticAt ℂ g p)

theorem combination :
    germAt g p hg ∈ equations f hf ↔
      ∃ c : J → V → ℂ, (∀ i, AnalyticAt ℂ (c i) p) ∧
        ∀ᶠ z in 𝓝 p, g z = ∑ i, c i z * f i z := by
  have sum (c : J → V → ℂ) (hc : ∀ i, AnalyticAt ℂ (c i) p) :
      (∀ᶠ z in 𝓝 p, g z = ∑ i, c i z * f i z) ↔
        ∑ i, germAt (c i) p (hc i) * germAt (f i) p (hf i) = germAt g p hg := by
    have ht : AnalyticAt ℂ (fun z => ∑ i, c i z * f i z) p :=
      Finset.analyticAt_fun_sum _ (fun i _ => (hc i).mul (hf i))
    change (g =ᶠ[𝓝 p] fun z => ∑ i, c i z * f i z) ↔ _
    rw [← germAt_eq_iff hg ht,germAt_sum (fun i z => c i z * f i z) p
      (fun i => (hc i).mul (hf i)) ht,eq_comm]
    rfl
  rw [equations,Ideal.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨a,ha⟩
    choose c hc e using fun i => exists_germAt_representative (a i) p
    refine ⟨c,hc,(sum c hc).mpr ?_⟩
    simpa only [e] using ha
  rintro ⟨c,hc,e⟩
  exact ⟨fun i => germAt (c i) p (hc i),(sum c hc).mp e⟩

theorem pow_germ (n : ℕ) :
    germAt (g ^ n) p (hg.pow n) = germAt g p hg ^ n := by
  apply Subtype.ext
  exact Germ.coe_pow (fun x => g (x+p)) n

theorem power_iff :
    germAt g p hg ∈ (equations f hf).radical ↔
    ∃ (n : ℕ) (_ : 0 < n) (c : J → V → ℂ), (∀ i, AnalyticAt ℂ (c i) p) ∧
      ∀ᶠ z in 𝓝 p, g z ^ n = ∑ i, c i z * f i z := by
  rw [Ideal.mem_radical_iff]
  constructor
  · rintro ⟨n,h⟩
    refine ⟨n+1,Nat.succ_pos _,(combination f hf (hg.pow (n+1))).mp ?_⟩
    rw [pow_germ hg,pow_succ]
    exact (equations f hf).mul_mem_right _ h
  rintro ⟨n,_,h⟩
  refine ⟨n,?_⟩
  rw [← pow_germ hg]
  exact (combination f hf (hg.pow n)).mpr h
end Oka.Nullstellensatz

