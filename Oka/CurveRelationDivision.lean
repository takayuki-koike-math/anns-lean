module

public import Oka.CurveOrder

/-! A relation on minimal generators is divisible by the parameter as a relation when the parameter is regular on the stalk. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Curve
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Stein.Thickening
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {U V W Z : Opens Y} {p : Y} {I J L : Type}
variable {N M : SheafOfModules.{0} B.R}
variable (c : Coordinate B)
open ComplexStalk PowerBound
variable [Fintype I] {s : I → Sec N U}


theorem divide_relation (hm : Minimal s p) (hi : Function.Injective (mult c N p))
    {i : V ≤ U} (hv : p ∈ V) {a : Row B.R I V} (ha : Equation N s i a) :
    ∃ (W : Opens Y) (j : W ≤ V), p ∈ W ∧ ∃ b : Row B.R I W, Equation N s (j.trans i) b ∧
      ∀ r, ρ B.R j (a r) = ρ B.R le_top (c.parameter p) * b r := by
  choose W j hw d hd using fun r => c.divide hv (a r)
  obtain ⟨Z,k,hz,l⟩ := refine_all hv hw
  let b : Row B.R I Z := fun r => ρ B.R (l r) (d r)
  have hb (r : I) : ρ B.R k (a r) = ρ B.R le_top (c.parameter p) * b r := by
    have e := hd r
    rw [hm i hv a ha r,map_zero,map_zero,sub_zero] at e
    rw [← Transfer.rr (l r) (j r),e,map_mul,Transfer.rr]
  have hzero : ρ B.R (le_top (a := Z)) (c.parameter p) • combine s (k.trans i) b = 0 := by
    have e := Equation.restrict N ha k
    simpa only [Equation,cut,combine,hb,mul_smul,← Finset.smul_sum] using e
  have hg : germ c.atlas.scalars N hz (combine s (k.trans i) b) = 0 := by
    apply hi
    rw [mult,scale_germ,hzero,at_zero,map_zero]
  obtain ⟨P,hp,m,he⟩ := vanishes hg
  refine ⟨P,m.trans k,hp,cut m b,?_,?_⟩
  · rw [← combine_cut s (k.trans i) m] at he
    exact he
  intro r
  rw [← Transfer.rr m k,hb,map_mul,Transfer.rr]

theorem relation_order (hm : Minimal s p) (hi : Function.Injective (mult c N p))
    (r : I) (n : ℕ) {i : V ≤ U} (hv : p ∈ V) {a : Row B.R I V} (ha : Equation N s i a)
    (d : Coeff B.R V) (he : a r = ρ B.R le_top (c.parameter p) ^ n * d) :
    B.ev ⟨p,hv⟩ d = 0 := by
  induction n generalizing V with
  | zero =>
    rw [pow_zero,one_mul] at he
    exact he ▸ hm i hv a ha r
  | succ n ih =>
    obtain ⟨W,j,hw,b,hb,e⟩ := divide_relation c hm hi hv ha
    have hh : b r = ρ B.R le_top (c.parameter p) ^ n * ρ B.R j d := by
      apply c.cancel_eq p
      rw [← e,he,map_mul,map_pow,Transfer.rr,pow_succ',mul_assoc]
    have hz := ih hw hb _ hh
    rw [B.res] at hz
    exact hz

end Oka.Grauert.Curve
