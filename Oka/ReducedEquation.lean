module

public import Oka.RadicalDivision
public import Oka.PrincipalBricks

/-! A reduced local equation for the zero set of a single nonzero holomorphic germ. -/

@[expose] public section
noncomputable section
open Set Filter Polynomial
open scoped Topology ContDiff Classical
namespace Oka.Cartan
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
open HolGerm Second FiniteMap Third Weak
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]


variable {p : V} {d f g : V → ℂ}

theorem zero_germ (hf : AnalyticAt ℂ f p) :
    germAt f p hf = 0 ↔ ∀ᶠ x in 𝓝 p, f x = 0 :=
  germAt_eq_iff hf (analyticAt_const (v := (0:ℂ)))

theorem zero_of_power {n : ℕ} (hf : AnalyticAt ℂ f p) (hg : AnalyticAt ℂ g p)
    (h : germAt g p hg ∣ germAt f p hf ^ n) :
    ∀ᶠ y in 𝓝 p, g y = 0 → f y = 0 := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb,rfl⟩ := exists_germAt_representative a p
  have he := (germAt_eq_iff (hf.pow n) (hg.mul hb)).mp
    (show germAt f p hf ^ n = germAt g p hg * germAt b p hb from ha)
  filter_upwards [he] with y hy h'
  have hh : f y ^ n = g y * b y := hy
  rw [h',zero_mul] at hh
  exact eq_zero_of_pow_eq_zero hh

def ReducedAt (f : V → ℂ) (p : V) := ∃ d, EquationAt {x | f x = 0} d p

theorem regular_reduced [FiniteDimensional ℂ V] {u : V × ℂ → ℂ} (hu : AnalyticAt ℂ u 0)
    (hn : ¬ ∀ᶠ y in 𝓝 (0:ℂ), u (0,y) = 0) : ReducedAt u 0 := by
  obtain ⟨P,a,hm,h0,ha,he⟩ := prepared_polynomial_factor u hu hn
  obtain ⟨Q,n,hq,hd,hpow,_,hr⟩ := reduced_distinguished hm h0
  obtain ⟨c,hc,ht,hf⟩ := form_lift hq
  have hg : germAt (polynomialFamily c) 0 (polynomialFamily_analytic c 0 hc) =
      polynomial Q := by rw [family_zero_germ hc,hf]
  have hb : ofFun (branch c) (branch_analytic hc) ≠ 0 := by
    rw [branch_germ hc,hf]
    exact hr
  have hz : ∀ᶠ y in 𝓝 (0 : V × ℂ), u y = 0 → polynomialFamily c y = 0 := by
    apply zero_of_power (n := n) (polynomialFamily_analytic c 0 hc) hu
    rw [hg,germAt_zero_center,he,← map_pow]
    obtain ⟨v,hv⟩ := hpow
    rw [hv,map_mul]
    obtain ⟨b,hb'⟩ := ha.exists_right_inv
    exact ⟨b * polynomial v,by rw [mul_mul_mul_comm,hb',one_mul]⟩
  have hz' : ∀ᶠ y in 𝓝 (0 : V × ℂ), polynomialFamily c y = 0 → u y = 0 := by
    apply zero_of_power (n := 1) hu (polynomialFamily_analytic c 0 hc)
    rw [hg,germAt_zero_center,he,pow_one]
    exact dvd_mul_of_dvd_right (map_dvd polynomial hd) a
  refine ⟨polynomialFamily c,polynomialFamily_analytic c 0 hc,?_,hz,?_⟩
  · rw [hg]
    exact fun h => hq.ne_zero ((polynomial_eq_zero_iff _).mp h)
  · intro v hv hz''
    apply family_division hc ht hb hv
    filter_upwards [hz',hz''] with y hy h' h using h' (hy h)

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]

theorem ReducedAt.transfer {e : V ≃ W} {u : W → ℂ}
    (he : AnalyticAt ℂ e p) (hs : AnalyticAt ℂ e.symm (e p))
    (h : ReducedAt (u ∘ e) p) : ReducedAt u (e p) := by
  obtain ⟨d,hd⟩ := h
  have ht : Tendsto e.symm (𝓝 (e p)) (𝓝 p) := by simpa using hs.continuousAt.tendsto
  refine ⟨d ∘ e.symm,hd.hol.comp_of_eq hs (e.symm_apply_apply p),?_,?_,?_⟩
  · intro h
    apply hd.nz
    rw [zero_germ] at h ⊢
    simpa using he.continuousAt.tendsto.eventually h
  · filter_upwards [ht.eventually hd.zero] with y hy hy'
    exact hy (show u (e (e.symm y)) = 0 by simpa using hy')
  · intro f hf hz
    obtain ⟨b,hb,hb'⟩ := hd.div (f ∘ e) (hf.comp he) (he.continuousAt.tendsto.eventually hz)
    refine ⟨b ∘ e.symm,hb.comp_of_eq hs (e.symm_apply_apply p),?_⟩
    filter_upwards [ht.eventually hb'] with y hy
    simpa using hy

theorem product_reduced [FiniteDimensional ℂ V] {u : V × ℂ → ℂ}
    (hu : AnalyticAt ℂ u 0) (hn : germAt u 0 hu ≠ 0) : ReducedAt u 0 := by
  obtain ⟨L,hL⟩ := simultaneous_regular_direction (fun _ : Unit => u) (fun _ => hu)
  rw [germAt_zero_center] at hn
  have h := regular_reduced (hu.comp_of_eq (L.analyticAt 0) (map_zero L)) (hL () hn)
  simpa using ReducedAt.transfer (e := L.toEquiv) (u := u)
    (L.analyticAt 0) (L.symm.analyticAt _) h

theorem reduced_at [FiniteDimensional ℂ V] (hg : AnalyticAt ℂ g p)
    (hn : germAt g p hg ≠ 0) : ReducedAt g p := by
  rcases Nat.eq_zero_or_pos (Module.finrank ℂ V) with h|h
  · have : Subsingleton V := Module.finrank_zero_iff.mp h
    have hne : g p ≠ 0 := by
      intro he
      exact hn ((zero_germ hg).mpr (Eventually.of_forall (fun y => by rwa [Subsingleton.elim y p])))
    refine ⟨fun _ => 1,analyticAt_const,?_,?_,fun f hf _ => ⟨f,hf,by simp⟩⟩
    · intro hz
      exact one_ne_zero (α := ℂ) ((zero_germ _).mp hz).self_of_nhds
    · filter_upwards [hg.continuousAt.eventually_ne hne] with y hy h using (hy h).elim
  let n := Module.finrank ℂ V - 1
  let L : ((Fin n → ℂ) × ℂ) ≃L[ℂ] V :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod,n]; omega)
  let e := L.toEquiv.trans (Equiv.addRight p)
  have h0 : e 0 = p := by change L 0 + p = p; simp
  have he : AnalyticAt ℂ e 0 := (L.analyticAt _).add analyticAt_const
  have hs : AnalyticAt ℂ e.symm (e 0) :=
    (L.symm.analyticAt _).comp (analyticAt_id.add analyticAt_const)
  have ha : AnalyticAt ℂ (g ∘ e) 0 := hg.comp_of_eq he h0
  have hb : germAt (g ∘ e) 0 ha ≠ 0 := by
    intro hz
    apply hn
    rw [zero_germ] at hz ⊢
    have ht := hs.continuousAt.tendsto
    rw [e.symm_apply_apply,h0] at ht
    simpa using ht.eventually hz
  exact h0 ▸ ReducedAt.transfer (u := g) he hs (product_reduced ha hb)

end Oka.Cartan
