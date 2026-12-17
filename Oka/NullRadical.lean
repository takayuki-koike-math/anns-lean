module

public import Oka.NullPrimes

/-! The local analytic Nullstellensatz, in the direction from set-theoretic vanishing to radical membership. There is no reducedness or regularity assumption on the ideal. -/

@[expose] public section
noncomputable section
namespace Oka.Nullstellensatz
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
open scoped Topology Classical ContDiff
open Set Filter Metric Polynomial HolGerm
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem family_radical (I : Ideal (HolGerm V)) (a : HolGerm V) [FiniteDimensional ℂ V] :
    a ∈ I.radical ↔
    ∀ (ι : Type) (U : Ultrafilter ι) (x : ι → V) (hx : Tendsto x (U : Filter ι) (𝓝 0)),
      I ≤ RingHom.ker (atFamily hx) → atFamily hx a = 0 := by
  rw [Ideal.radical_eq_sInf,Ideal.mem_sInf]
  constructor
  · intro h ι U x hx he
    let _ := ultraField U
    exact h (I := RingHom.ker (atFamily hx)) ⟨he,RingHom.ker_isPrime _⟩
  · intro h J hJ
    obtain ⟨ι,U,x,hx,e⟩ := primes V J hJ.2
    exact (e a).mpr (h ι U x hx (fun b hb => (e b).mp (hJ.1 hb)))

theorem at_center {ι : Type} {U : Ultrafilter ι} {x : ι → V}
    (hx : Tendsto x (U : Filter ι) (𝓝 0)) {p : V} {f : V → ℂ} (hf : AnalyticAt ℂ f p) :
    atFamily hx (germAt f p hf) = 0 ↔ ∀ᶠ i in (U : Filter ι), f (x i + p) = 0 :=
  coe_zero U (f := fun i => f (x i + p))

variable {J : Type} [Finite J] {p : V} {g : V → ℂ} (f : J → V → ℂ)
variable (hf : ∀ i, AnalyticAt ℂ (f i) p) (hg : AnalyticAt ℂ g p)

abbrev equations := Ideal.span (Set.range fun i => germAt (f i) p (hf i))

theorem radical [FiniteDimensional ℂ V]
    (h : ∀ᶠ z in 𝓝 p, (∀ i, f i z = 0) → g z = 0) :
    germAt g p hg ∈ (equations f hf).radical := by
  apply (family_radical _ _).mpr
  intro ι U x hx e
  have hy : Tendsto (fun i => x i + p) (U : Filter ι) (𝓝 p) := by
    simpa only [zero_add] using hx.add_const p
  have hz : ∀ᶠ i in (U : Filter ι), ∀ j, f j (x i + p) = 0 := by
    rw [Filter.eventually_all]
    exact fun j => (at_center hx (hf j)).mp (e (Ideal.subset_span (Set.mem_range_self j)))
  exact (at_center hx hg).mpr (((hy.eventually h).and hz).mono fun _ k => k.1 k.2)
end Oka.Nullstellensatz
