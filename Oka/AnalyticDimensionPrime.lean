module

public import Oka.AnalyticDimensionRegularSheet
public import Oka.AnalyticDimensionFinite

/-! Upper semicontinuity of the Krull dimension and equidimensionality near an analytically irreducible germ. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticDimension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Second FiniteMap Third HolGerm Weak
variable {V B : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [NormedAddCommGroup B] [NormedSpace ℂ B]
variable {Z S T : Set V} {a : V} {π : V → B} {f g : V → ℂ}

variable [FiniteDimensional ℂ V]

theorem upper (hZ : AnalyticSetAt Z a) (ha : a ∈ Z) :
    ∀ᶠ z in 𝓝 a, z ∈ Z → dim Z z ≤ dim Z a := by
  obtain ⟨n,π,T,h,e⟩ := parametrization hZ ha
  have k := h.hol.continuousAt.tendsto
  rw [h.center] at k
  filter_upwards [k.eventually h.toSmall.finiteAt,e.eventually_nhds] with z hz he hu
  rw [dim_congr he,dim_congr e,dimension_dominant h]
  exact finite_at_bound hz (he.self_of_nhds.mp hu)

theorem prime_constant (hZ : AnalyticSetAt Z a) (ha : a ∈ Z)
    (hp : (Third.ideal Z a).IsPrime) :
    ∀ᶠ z in 𝓝 a, z ∈ Z → dim Z z = dim Z a := by
  obtain ⟨n,π,T,h,e⟩ := parametrization hZ ha
  rw [ideal_eq e] at hp
  obtain ⟨t,m,c,M⟩ := h.primitive hp
  obtain ⟨d,J,k,_⟩ := M.chart h (one_ne_zero : (1 : HolGerm (Space n)) ≠ 0)
  filter_upwards [(k.dense hp).dense,(sheet k).eventually_nhds,e.eventually_nhds,
    upper h.space h.point,analytic_near h.space] with z hq hs he u hT hz
  have l := he.self_of_nhds.mp hz
  rw [dim_congr he,dim_congr e]
  refine le_antisymm (u l) ?_
  obtain ⟨w,hw,hw',hw''⟩ := ((hq l).and_eventually (hs.and (upper hT l))).exists
  exact (hw' hw).symm.le.trans (hw'' hw.1)
end Oka.Grauert.AnalyticDimension
