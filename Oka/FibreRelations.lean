module

public import Oka.FiniteImage

/-! Push linear tests through a finite projection. Coefficients may vary in the fibre. -/

@[expose] public section
noncomputable section
open Set Filter Polynomial
open scoped Topology ContDiff Classical
namespace Oka.FiniteMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
open Second Metric HolGerm
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]

variable {I : Type} [Fintype I]

def Along (π : V → B) (Z : Set V) (A : V → (I → ℂ) → Prop) (x : B) (v : I → ℂ) :=
  ∀ z ∈ Z, π z = x → A z v

def LinearTest (f : I → V → ℂ) (z : V) (v : I → ℂ) := (∑ i, f i z * v i) = 0

/-- The same finite family works for the direct sum of the local rings of a fibre
at every nearby point. Representatives f z need only be analytic at z. -/
def Spans (π : V → B) (Z : Set V) (p : B) : Prop :=
  ∃ (n : ℕ) (G : Fin n → V → ℂ), (∀ i, ∀ z, AnalyticAt ℂ (G i) z) ∧
    ∀ᶠ q in 𝓝 p, ∀ f : V → V → ℂ, (∀ z ∈ Z, π z = q → AnalyticAt ℂ (f z) z) →
      ∃ c : Fin n → B → ℂ, (∀ i, AnalyticAt ℂ (c i) q) ∧
        ∀ z ∈ Z, π z = q → ∀ᶠ w in 𝓝 z, w ∈ Z → f z w = ∑ i, c i (π w) * G i w

structure Works (π : V → B) : Prop where
  zero : π 0 = 0
  cont : Continuous π
  image : ∀ {Z}, AnalyticSetAt Z 0 → Shrinks π Z → AnalyticSetAt (π '' Z) 0
  spans : ∀ {Z}, AnalyticSetAt Z 0 → Shrinks π Z → Spans π Z 0
  rel : ∀ {Z}, AnalyticSetAt Z 0 → Shrinks π Z →
    ∀ {J : Type} [Fintype J] (f : J → V → ℂ), (∀ i, AnalyticAt ℂ (f i) 0) →
      Restricts (0 : B) (Along π Z (LinearTest f))

omit [Fintype I] in
theorem restrict_congr {p : V} {A C : V → (I → ℂ) → Prop} (h : Restricts p A)
    (e : ∀ᶠ x in 𝓝 p, ∀ v, A x v ↔ C x v) : Restricts p C := by
  intro D hD
  obtain ⟨n,G,ha,hg,hgen⟩ := h _ hD
  refine ⟨n,G,ha,?_,?_⟩
  · filter_upwards [e,hg] with x he hx v using ⟨(hx v).1,(he _).mp (hx v).2⟩
  · filter_upwards [e.eventually_nhds,hgen] with q hq h f hf hv
    apply h f hf
    filter_upwards [hq,hv] with x he hx using ⟨hx.1,(he _).mpr hx.2⟩

variable {π : V → B} {Z : Set V}

theorem Works.test (h : Works π) (hZ : AnalyticSetAt Z 0) (hs : Shrinks π Z)
    {A : V → (I → ℂ) → Prop} (ha : Tests 0 A) :
    Restricts (0 : B) (Along π Z A) := by
  induction ha with
  | @equation S he a ha =>
    obtain ⟨n,f,hf,hf'⟩ := he
    have h' : AnalyticSetAt (Z ∩ S) 0 := by
      obtain ⟨m,g,hg,hg'⟩ := hZ.cuts f hf
      refine ⟨m,g,hg,?_⟩
      filter_upwards [hf',hg'] with z hz hzz
      rw [Set.mem_inter_iff,hz]
      exact hzz
    apply (h.rel h' (fun {_} e => (hs e).mono fun _ hx z hz => hx z hz.1) a ha).congr
    intro x v
    simp only [Along, LinearTest, mem_inter_iff]
    exact ⟨fun he z hz hx hS => he z ⟨hz,hS⟩ hx, fun he z hz hx => he z hz.1 hx hz.2⟩
  | trivial => exact (Restricts.trivial _).congr (fun _ _ => by simp [Along])
  | and _ _ i j =>
    apply (i.and j).congr
    intro x v
    exact ⟨fun h z hz hx => ⟨h.1 z hz hx, h.2 z hz hx⟩, fun h =>
      ⟨fun z hz hx => (h z hz hx).1, fun z hz hx => (h z hz hx).2⟩⟩
  | all _ _ ih =>
    apply (Restricts.all _ ih).congr
    exact fun _ _ => ⟨fun h z hz hx i => h i z hz hx, fun h i z hz hx => h z hz hx i⟩

theorem test_matrix {J : Type} [Fintype J] {A : V → (J → ℂ) → Prop}
    (h : Tests 0 A) (r : I → J → V → ℂ) (hr : ∀ i j, AnalyticAt ℂ (r i j) 0) :
    Tests (0 : V) (fun x v => A x (fun j => ∑ i, r i j x * v i)) := by
  induction h with
  | equation he a ha =>
    apply (Tests.equation he (fun i x => ∑ j, a j x * r i j x)
      (fun i => analytic_sum _ (fun j x => a j x * r i j x) (fun j _ => (ha j).mul (hr i j)))).congr
    intro x v
    simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  | trivial => exact Tests.trivial
  | and _ _ i j => exact i.and j
  | all _ _ ih => exact Tests.all _ ih

variable [FiniteDimensional ℂ V] {T : Set (V × ℂ)}

theorem Model.relations (M : Model T) (h : Works π) (hs : Shrinks π (Prod.fst '' T))
    (f : I → V × ℂ → ℂ) (hf : ∀ i, AnalyticAt ℂ (f i) 0) :
    Restricts (0 : B) (Along (π ∘ Prod.fst) T (LinearTest f)) := by
  choose r hr he using fun i => interpolate M.analytic M.top univ (f i) (fun y hy => by
    rw [M.centred y hy]
    exact ⟨f i,hf i,by simp⟩)
  apply restrict_congr (h.test M.image_analytic hs (test_matrix (M.tests M.d) r hr))
  have ev := hs (M.eqn.and (Filter.eventually_all.mpr he))
  filter_upwards [ev] with x hx v
  have eq (w : V) (hw : w ∈ Prod.fst '' T) (hxw : π w = x)
      (y : ℂ) (hy : M.solutions w y) :
      (word M.d (fun j => ∑ i, r i j w * v i)).eval y = ∑ i, f i (w,y) * v i := by
    have e (i) := (hx w hw hxw).2 i y hy.1 (mem_univ _)
    simp only [← e, word_eval, polynomialFamily_eq_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
  constructor
  · rintro hv ⟨w,y⟩ hw hxw
    have hw' : w ∈ Prod.fst '' T := ⟨(w,y),hw,rfl⟩
    have hy := ((hx w hw' hxw).1 y).mp hw
    exact (eq w hw' hxw y hy).symm.trans (hv w hw' hxw y hy)
  · intro hv w hw hxw y hy
    rw [eq w hw hxw y hy]
    exact hv (w,y) (((hx w hw hxw).1 y).mpr hy) hxw

end Oka.FiniteMap
