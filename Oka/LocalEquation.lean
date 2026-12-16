module

public import Oka.PrincipalVanishing
public import Oka.Logarithm
public import Oka.Relations

/-! Uniqueness and analytic dependence of division by a reduced local equation. -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology ContDiff Classical
namespace Oka.Cartan
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
open Metric Complex
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]


variable {d f b c : V → ℂ} {K Z : Set V} {x : V}

def Divides (d f : V → ℂ) (x : V) :=
  ∃ b : V → ℂ, AnalyticAt ℂ b x ∧ ∀ᶠ y in 𝓝 x, f y = d y * b y

structure EquationAt (Z : Set V) (d : V → ℂ) (x : V) : Prop where
  hol : AnalyticAt ℂ d x
  nz : germAt d x hol ≠ 0
  zero : Vanish Z d x
  div : ∀ f : V → ℂ, AnalyticAt ℂ f x → Vanish Z f x → Divides d f x

def Equation (Z K : Set V) (d : V → ℂ) :=
  ∀ x ∈ K, ∀ᶠ y in 𝓝 x, EquationAt Z d y

theorem EquationAt.cancel (hd : EquationAt Z d x) (hb : AnalyticAt ℂ b x)
    (hc : AnalyticAt ℂ c x) (e : ∀ᶠ y in 𝓝 x, d y * b y = d y * c y) :
    b =ᶠ[𝓝 x] c := by
  apply (germAt_eq_iff hb hc).mp
  apply mul_left_cancel₀ hd.nz
  exact germAt_congr (hd.hol.mul hb) (hd.hol.mul hc) e

theorem EquationAt.congr (hd : EquationAt Z d x) (e : d =ᶠ[𝓝 x] c) : EquationAt Z c x := by
  refine ⟨hd.hol.congr e,?_,?_,?_⟩
  · rw [← germAt_congr hd.hol _ e]
    exact hd.nz
  · filter_upwards [hd.zero,e] with y hy he z
    exact he.symm.trans (hy z)
  · intro f hf hz
    obtain ⟨b,hb,he⟩ := hd.div f hf hz
    refine ⟨b,hb,?_⟩
    filter_upwards [e,he] with y hy h
    rw [h,hy]

theorem EquationAt.mul (hd : EquationAt Z d x) (hb : AnalyticAt ℂ b x) (hn : b x ≠ 0) :
    EquationAt Z (fun y => d y * b y) x := by
  refine ⟨hd.hol.mul hb,?_,?_,?_⟩
  · rw [germAt_mul d b x hd.hol hb]
    apply mul_ne_zero hd.nz
    intro h
    exact hn (by rw [← germAt_value b x hb,h,map_zero])
  · filter_upwards [hd.zero] with y hy z
    rw [hy z,zero_mul]
  · intro f hf hz
    obtain ⟨c,hc,he⟩ := hd.div f hf hz
    refine ⟨fun y => c y / b y,hc.div hb hn,?_⟩
    filter_upwards [he,hb.continuousAt.eventually_ne hn] with y hy h
    rw [hy,mul_assoc,mul_div_cancel₀ _ h]

def ratio (d f : V → ℂ) (x : V) : ℂ := if h : Divides d f x then Classical.choose h x else 0

theorem ratio_eq (hd : EquationAt Z d x) (hb : AnalyticAt ℂ b x)
    (he : ∀ᶠ y in 𝓝 x, f y = d y * b y) : ratio d f x = b x := by
  have h : Divides d f x := ⟨b,hb,he⟩
  rw [ratio,dite_eq_left h]
  obtain ⟨hc,hc'⟩ := Classical.choose_spec h
  exact (hd.cancel hc hb (by
    filter_upwards [he,hc'] with y hy h' using h'.symm.trans hy)).self_of_nhds

theorem ratio_near (hd : ∀ᶠ y in 𝓝 x, EquationAt Z d y)
    (hf : AnalyticAt ℂ f x) (hz : Vanish Z f x) :
    AnalyticAt ℂ (ratio d f) x ∧ ∀ᶠ y in 𝓝 x, f y = d y * ratio d f y := by
  obtain ⟨b,hb,he⟩ := hd.self_of_nhds.div f hf hz
  have h : ratio d f =ᶠ[𝓝 x] b := by
    filter_upwards [hd,hb.eventually_analyticAt,he.eventually_nhds] with y h1 h2 h3
    exact ratio_eq h1 h2 h3
  refine ⟨hb.congr h.symm,?_⟩
  filter_upwards [he,h] with y e e'
  rw [e,e']

theorem ratio_ne (hd : ∀ᶠ y in 𝓝 x, EquationAt Z d y) (hf : EquationAt Z f x) :
    ratio d f x ≠ 0 := by
  obtain ⟨hb,he⟩ := ratio_near hd hf.hol hf.zero
  obtain ⟨c,hc,he'⟩ := hf.div d hd.self_of_nhds.hol hd.self_of_nhds.zero
  have hh := hd.self_of_nhds.cancel (hb.mul hc) (analyticAt_const (v := (1:ℂ))) (by
    filter_upwards [he,he'] with y hy hy'
    rw [Pi.mul_apply,← mul_assoc,← hy,← hy',mul_one])
  exact left_ne_zero_of_mul (show ratio d f x * c x ≠ 0 from ne_of_eq_of_ne hh.self_of_nhds one_ne_zero)

theorem Equation.generates (h : Equation Z K d) : Generates Z K d := by
  refine ⟨fun x hx => (h x hx).self_of_nhds.hol,fun x hx => (h x hx).self_of_nhds.zero,?_⟩
  intro A ha f hf hz
  have hh := fun x hx => ratio_near (h x (ha hx)) (hf x hx) (hz x hx)
  exact ⟨ratio d f,fun x hx => (hh x hx).1,fun x hx => (hh x hx).2⟩

end Oka.Cartan
