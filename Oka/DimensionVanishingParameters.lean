module

public import Oka.DimensionVanishingChart
public import Oka.AnalyticDimensionParameterOpen

/-! Extending a parameter tuple as an ordinary function to express the discrete fibre condition on a compact neighborhood. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.DimensionVanishing
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan SiteSections Resolution
variable {X : Type} [TopologicalSpace X] {k : ℕ} {C K L E F G : Set X}
variable {U V W : Opens X} {t : X → Fin k → ℂ} {D B : Fin k → Set ℂ}
variable {A : Functions X} [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)} {M : SheafOfModules.{0} R}
variable (J : InjectiveResolution M) (T : Thickening R A) (m : Coherent R M)

open AnalyticDimension

theorem local_coordinates (a : Atlas A) (h : AnalyticSubset A E)
    {p : X} (hp : p ∈ E) (b : localDim A E p ≤ k) (u : p ∈ U) (H : SteinOpen A U) :
    ∃ t : X → Fin k → ℂ, ContinuousOn t U ∧ (∀ V : Opens X, V ≤ U → Coordinates A V t) ∧
      ∀ᶠ x in 𝓝 p, x ∈ E → ∀ᶠ y in 𝓝 x, y ∈ E → t y = t x → y = x := by
  let _ : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  let z : U := ⟨p,u⟩
  have au := open_atlas a U
  have hu := open_analytic a h U
  have r := (open_localDim a h z).le.trans b
  obtain ⟨s,w⟩ := parameters au H hu r
  let t := fun x : X => if hx : x ∈ U then (onOpen A U).tuple s ⟨x,hx⟩ else 0
  have e (x : U) : t x.val = (onOpen A U).tuple s x := dite_eq_left x.property
  refine ⟨t,?_,?_,?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun x : U => t x.val)
    simp only [e]
    exact continuous_pi fun i => (onOpen A U).continuous (s i)
  · intro V i j
    obtain ⟨q,g⟩ := (chart_of_le A i).globals (s j)
    exact ⟨q,fun x => (g x).trans (congrFun (e (Set.inclusion i x)).symm j)⟩
  · have f := w.near au hu hp
    have c := U.isOpen.isOpenEmbedding_subtypeVal
    change ∀ᶠ x in 𝓝 z.val, x ∈ E → ∀ᶠ y in 𝓝 x, y ∈ E → t y = t x → y = x
    rw [← c.map_nhds_eq,Filter.eventually_map]
    filter_upwards [f] with x hx hxE
    rw [← c.map_nhds_eq,Filter.eventually_map]
    have r := hx hxE
    unfold Parameters at r
    filter_upwards [r] with y hy hyE eq
    rw [e,e] at eq
    exact congrArg Subtype.val (hy hyE eq)
end Oka.Grauert.DimensionVanishing
