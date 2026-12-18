module

public import ANNS.ChapterIII.LocalParametrization

/-! # ANNS III.2.43. A connected dense sheet locus avoiding any prescribed proper analytic subgerm -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

set_option synthInstance.maxHeartbeats 240000
namespace ANNS.ChapterIII.Parametrization
open Filter Set
open scoped Topology Classical
open Oka Oka.Second Oka.FiniteMap Oka.HolGerm Oka.Weak Oka.Third

variable {V B : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    {Z T : Set V} {π : V → B} {a : V} {t : V → ℂ}
    {n m k : ℕ} {c : Fin (k+1) → B → ℂ} {d : B → ℂ} {J : B × ℂ → V}

variable {A Y : Set (Space n)}

theorem avoid_equation (hA : AnalyticSetAt A 0) (ha : 0 ∈ A) (hp : (ideal A 0).IsPrime)
    (hd : ringKrullDim (Oka.Third.LocalRing A 0) = m)
    {f : Space n → ℂ} (hf : AnalyticAt ℂ f 0) (hn : germAt f 0 hf ∉ ideal A 0) :
    ∃ (L : Change n m) (d : Space m → ℂ) (q : ℕ),
      (∀ᶠ z in 𝓝 0, z ∈ A → d (project L z) ≠ 0 → f z ≠ 0) ∧
        ArbitrarilySmall A L d q := by
  obtain ⟨L,Z,h,he⟩ := formula_160 hA ha hd
  rw [ideal_eq he] at hp hn
  obtain ⟨t,k,c,M⟩ := h.primitive hp
  obtain ⟨u,hu,hf'⟩ := h.avoid hp hf hn
  obtain ⟨d,J,C,hJ⟩ := M.chart h hu
  obtain ⟨q,_,hs⟩ := boxes_of_chart C hp he
  have ht := h.hol.continuousAt.tendsto
  rw [h.center] at ht
  refine ⟨L,d,q,?_,hs⟩
  filter_upwards [ht.eventually hJ,hf',he] with z hz hz' he' hza hzd
  exact hz' (he'.mp hza) (hz hzd)

theorem avoid_germ (hA : AnalyticSetAt A 0) (ha : 0 ∈ A) (hp : (ideal A 0).IsPrime)
    (hd : ringKrullDim (Oka.Third.LocalRing A 0) = m) (hy : AnalyticSetAt Y 0)
    (hn : ¬ ∀ᶠ z in 𝓝 0, z ∈ A → z ∈ Y) :
    ∃ (L : Change n m) (d : Space m → ℂ) (q : ℕ),
      (∀ᶠ z in 𝓝 0, z ∈ A → d (project L z) ≠ 0 → z ∉ Y) ∧
        ArbitrarilySmall A L d q := by
  have hni : ¬ ideal Y 0 ≤ ideal A 0 := fun h ↦ hn (ideal_sub hy h)
  obtain ⟨u,hu,hu'⟩ := Set.not_subset.mp hni
  obtain ⟨f,hf,rfl⟩ := exists_germAt_representative u 0
  obtain ⟨L,d,q,hz,h⟩ := avoid_equation hA ha hp hd hf hu'
  refine ⟨L,d,q,?_,h⟩
  filter_upwards [hz,(mem_ideal hf).mp hu] with z he he' hza hzd hzy
  exact he hza hzd (he' hzy)

end ANNS.ChapterIII.Parametrization
