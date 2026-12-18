module

public import Oka.NullRelative
public import Oka.AnalyticStalkNoetherian

/-! Germs of sections on a reduced Stein chart. Local division is obtained by passing to the analytic coordinate image. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Nullstellensatz
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {p : Y} {J : Type} [Fintype J]
variable (D : Thickening S B) (b : Atlas B)

theorem chart (H : IsStein B) (p : Y) (f : J → B.Global) (g : B.Global)
    (h : ∀ y, (∀ j, B.val (f j) y = 0) → B.val g y = 0) :
    ∃ (n : ℕ) (_ : 0 < n) (c : J → stalk B.R p),
      (global B.R p g)^n = ∑ j, c j * global B.R p (f j) := by
  obtain ⟨I,fI,s,O,hO,t⟩ := H.coordinates p
  choose F hF e using fun j => t.repr p hO ⊤ trivial (f j)
  obtain ⟨G,hG,d⟩ := t.repr p hO ⊤ trivial g
  have k : ∀ᶠ z in 𝓝 (B.tuple s p), z ∈ B.tuple s '' (O : Set Y) →
      (∀ i, F i z = 0) → G z = 0 := by
    have E : ∀ᶠ y in 𝓝 p, (∀ i, F i (B.tuple s y) = 0) → G (B.tuple s y) = 0 := by
      filter_upwards [Filter.eventually_all.mpr e,d] with y hy dy he
      exact (dy trivial).symm.trans (h y fun j => (hy j trivial).trans (he j))
    filter_upwards [t.inverse p hO _ E] with z hz hz'
    obtain ⟨y,hy,rfl⟩ := hz'
    exact hz y hy rfl
  obtain ⟨n,hn,c,hc,he⟩ :=
    Oka.Nullstellensatz.relative F hF hG (t.image O le_rfl p hO) k
  have good : ∀ᶠ y in 𝓝 p, B.val g y ^ n = ∑ j, c j (B.tuple s y) * B.val (f j) y := by
    filter_upwards [Filter.eventually_all.mpr e,d,O.isOpen.mem_nhds hO,
      (B.tuple_cont s).continuousAt.tendsto.eventually he] with y hy dy oy t
    rw [Functions.val,dy trivial,t ⟨y,oy,rfl⟩]
    exact Finset.sum_congr rfl fun j _ => congrArg (_ * ·) (hy j trivial).symm
  obtain ⟨L,hL,oL,hp⟩ := mem_nhds_iff.mp good
  obtain ⟨V,i,hv,v,hv'⟩ := realize H.calculus s hc (show p ∈ (⟨L,oL⟩ : Opens Y) from hp)
  have eq : (ρ B.R (le_top : V ≤ ⊤) g) ^ n =
      ∑ j, v j * ρ B.R (le_top : V ≤ ⊤) (f j) := by
    apply B.ext
    intro x
    simp only [map_pow,map_sum,map_mul,hv',B.res]
    exact hL (i x.property)
  refine ⟨n,hn,fun j => germ B.R hv (v j),?_⟩
  simpa only [map_pow,map_sum,map_mul,StalkRing.restrict,global] using congrArg (germ B.R hv) eq
end Oka.Grauert.Nullstellensatz
