module

public import Oka.Interpolation

/-! One-step Weierstrass models for analytic sets with an isolated vertical fibre. -/

@[expose] public section
noncomputable section
open Set Filter Polynomial
open scoped Topology ContDiff Classical
namespace Oka.FiniteMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
open Second Metric HolGerm
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- All points in the fibres over nearby base points approach the origin. -/
def Shrinks {B : Type} [TopologicalSpace B] [Zero B] (π : V → B) (Z : Set V) : Prop :=
  ∀ {F : V → Prop}, (∀ᶠ z in 𝓝 (0 : V), F z) →
    ∀ᶠ x in 𝓝 (0 : B), ∀ z ∈ Z, π z = x → F z

structure Model (Z : Set (V × ℂ)) where
  d : ℕ
  c : Fin (d+1) → V → ℂ
  analytic : ∀ i, AnalyticAt ℂ (c i) 0
  top : ∀ x, c (Fin.last d) x = 1
  centred : ∀ y, polynomialFamily c (0,y) = 0 → y = 0
  m : ℕ
  a : Fin m → Fin (d+1) → V → ℂ
  coeff : ∀ j i, AnalyticAt ℂ (a j i) 0
  eqn : ∀ᶠ x in 𝓝 (0 : V), ∀ y, (x,y) ∈ Z ↔
    polynomialFamily c (x,y) = 0 ∧ ∀ j, polynomialFamily (a j) (x,y) = 0

variable {Z : Set (V × ℂ)}

omit [NormedSpace ℂ V] in
theorem vertical_regular {m : ℕ} {f : Fin m → V × ℂ → ℂ}
    (he : ∀ᶠ z in 𝓝 (0 : V × ℂ), z ∈ Z ↔ ∀ i, f i z = 0)
    (hs : Shrinks Prod.fst Z) : ∃ i, ¬ ∀ᶠ y in 𝓝 (0 : ℂ), f i (0,y) = 0 := by
  by_contra! h
  have ht : Tendsto (fun y : ℂ => ((0 : V),y)) (𝓝 0) (𝓝 0) :=
    (continuous_const.prodMk continuous_id).continuousAt
  have hv : ∀ᶠ y in 𝓝 (0 : ℂ), (0,y) ∈ Z := by
    filter_upwards [ht.eventually he, Filter.eventually_all.mpr h] with y hy hfy
    exact hy.mpr hfy
  obtain ⟨y, hy, hne⟩ := ((hv.filter_mono nhdsWithin_le_nhds).and
    (show ∀ᶠ y in 𝓝[≠] (0 : ℂ), y ≠ 0 from self_mem_nhdsWithin)).exists
  exact (hs (F := fun z => z.2 ≠ y)
    (continuous_snd.continuousAt.eventually_ne (Ne.symm hne))).self_of_nhds (0,y) hy rfl rfl

variable [FiniteDimensional ℂ V]

theorem exists_model (hZ : AnalyticSetAt Z 0) (hs : Shrinks Prod.fst Z) :
    Nonempty (Model Z) := by
  obtain ⟨m,f,hf,he⟩ := hZ
  obtain ⟨i,hi⟩ := vertical_regular he hs
  obtain ⟨P⟩ := Preparation.exists_germPreparation (f i) (hf i) hi
  let c := fun k : Fin (P.degree+1) => fun x => P.coefficient x k
  have hc (k) : AnalyticAt ℂ (c k) 0 := P.coefficient_analytic _
  have ht (x) : c (Fin.last P.degree) x = 1 := P.leading_one _
  have h0 (y) (hy : polynomialFamily c (0,y) = 0) : y = 0 := by
    rw [polynomialFamily_eq_sum, Fin.sum_univ_castSucc, ht, one_mul, Fin.val_last] at hy
    have h' (j : Fin P.degree) : c j.castSucc 0 = 0 := P.lower_zero _ j.isLt
    simp only [h', zero_mul, Finset.sum_const_zero, zero_add] at hy
    exact eq_zero_of_pow_eq_zero hy
  have hP : ∀ᶠ z in 𝓝 (0 : V × ℂ), z ∈ Z → polynomialFamily c z = 0 := by
    filter_upwards [P.factorization, P.unit_analytic.continuousAt.eventually_ne P.unit_nonzero, he]
      with z hz hu hze hzZ
    have hh := (hze.mp hzZ) i
    rw [hz, mul_eq_zero, or_iff_right hu] at hh
    rw [coefficientPolynomial_eval_sum, Finset.sum_range] at hh
    rw [polynomialFamily_eq_sum]
    exact hh
  choose a ha hae using fun j => interpolate hc ht univ (f j) (fun y hy => by
    rw [h0 y hy]
    exact ⟨f j,hf j, by simp⟩)
  refine ⟨⟨_, c, hc, ht, h0, m, a, ha, ?_⟩⟩
  have hall := all_roots_near hc ht (B := fun z => z ∈ Z ↔ ∀ j, f j z = 0)
    (fun y hy => by rw [h0 y hy]; exact he)
  filter_upwards [hs hP, hall, Filter.eventually_all.mpr hae] with x hx hxx hh y
  constructor
  · intro h
    have hcy := hx (x,y) h rfl h
    refine ⟨hcy, fun j => ?_⟩
    rw [hh j y hcy (mem_univ _)]
    exact ((hxx y hcy).mp h) j
  · rintro ⟨hcy,h⟩
    exact (hxx y hcy).mpr (fun j => (hh j y hcy (mem_univ _)).symm.trans (h j))

end Oka.FiniteMap
