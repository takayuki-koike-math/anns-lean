module

public import Oka.GlobalZerosVary
public import Oka.GlobalZerosEntire

/-! Pulling back a prescribed order from the complex line gives a power of a parameter times a unit, without a smoothness assumption. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.GlobalZeros
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing Stein.Thickening _root_.Oka.Grauert.Nullstellensatz
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {U V W : Opens Y} {p : Y} {E : Set Y}

variable (b : Atlas B) (H : IsStein B)
include H
theorem compose (h : B.Global) (g : ℂ → ℂ) (U : Opens Y)
    (e : ∀ x ∈ U, AnalyticAt ℂ g (B.val h x)) :
    ∃ a : Coeff B.R U, ∀ x : U, B.ev x a = g (B.val h x.val) := by
  let L := (ContinuousLinearMap.proj () : (Unit → ℂ) →L[ℂ] ℂ)
  exact H.calculus (fun _ : Unit => h) U (g ∘ L) fun x hx =>
    (show AnalyticAt ℂ g (L (B.tuple (fun _ : Unit => h) x)) from e x hx).comp
      (L.analyticAt _)

include b
theorem pull_order (p : Y) (h f : B.Global) (v : ℂ) (k : ℕ)
    (hv : B.val h p = v) (g : ℂ → ℂ) (hg : AnalyticAt ℂ g v) (he : g v = 1)
    (eq : ∀ᶠ y in 𝓝 p, B.val f y = (B.val h y - v) ^ k * g (B.val h y)) :
    ∃ u : stalk B.R p, IsUnit u ∧
      global B.R p f = (global B.R p h - global B.R p (b.scalars v)) ^ k * u := by
  have hh : Tendsto (B.val h) (𝓝 p) (𝓝 v) := hv ▸ (B.continuous h).tendsto p
  obtain ⟨U,l,o,hp⟩ := mem_nhds_iff.mp (eq.and (hh.eventually hg.eventually_analyticAt))
  let V : Opens Y := ⟨U,o⟩
  obtain ⟨a,ha⟩ := compose H h g V (fun _ hx => (l hx).2)
  refine ⟨germ B.R (show p ∈ V from hp) a,?_,?_⟩
  · rw [StalkRing.unit_iff (unthick B) b,eval_germ]
    change B.ev (⟨p,hp⟩ : V) a ≠ 0
    rw [ha,hv,he]
    exact one_ne_zero
  have hf : ρ B.R (le_top : V ≤ ⊤) f =
      (ρ B.R le_top h - ρ B.R le_top (b.scalars v)) ^ k * a := by
    apply B.ext
    intro y
    rw [map_mul,map_pow,map_sub,B.res,B.res,B.res,b.ev_scalars,ha]
    exact (l y.property).1
  have q := congrArg (germ B.R (show p ∈ V from hp)) hf
  rw [map_mul,map_pow,map_sub,StalkRing.restrict,StalkRing.restrict,StalkRing.restrict] at q
  exact q

theorem simultaneous (r : ℕ → Y) (h : B.Global) (hr : ∀ n : ℕ, B.val h (r n) = n)
    (m : ℕ → ℕ) :
    ∃ f : B.Global, ∀ n : ℕ, ∃ u : stalk B.R (r n), IsUnit u ∧
      global B.R (r n) f =
        (global B.R (r n) h - global B.R (r n) (b.scalars n)) ^ m n * u := by
  obtain ⟨F,hF,q⟩ := taylor_orders m
  obtain ⟨f,hf⟩ := compose H h F ⊤ (fun _ _ => hF _)
  refine ⟨f,fun n => ?_⟩
  obtain ⟨g,hg,he,e⟩ := q n
  refine pull_order b H _ _ f _ _ (hr n) g hg he ?_
  have k := (B.continuous h).tendsto (r n)
  rw [hr] at k
  filter_upwards [k.eventually e] with y hy
  exact (hf ⟨y,trivial⟩).trans hy
end Oka.Grauert.GlobalZeros
