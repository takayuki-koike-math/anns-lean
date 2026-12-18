module

public import Oka.LocalDimensionStrata
public import Oka.FibreDimensionSubset
public import Oka.GrauertLocalRelativeRemmert

/-! Analyticity of fibre-dimension strata without global countability or separation assumptions. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.LocalDimension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Stein.Open Locality AnalyticDimension
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y} {x p : X} {y : Y}
variable {E F K : Set X} {U : Opens X}
variable {D : Set Y} {V : Opens Y} {f : TopCat.of X ⟶ TopCat.of Y}
variable {q d n k : ℕ}

theorem stratum_small [T2Space Y] [SecondCountableTopology Y] (a : Atlas A) (b : Atlas B)
    (g : Map A B f) (h : AnalyticSubset A E) (q : ℕ) :
    AnalyticSubset A (stratum A f E q) := by
  let _ := b.locallyCompact
  apply analytic_local
  intro x
  obtain ⟨U,_,u,t,s,_⟩ := a.small_stein x ⊤ trivial
  let _ := (a.open_atlas U).locallyCompact
  let j := AnalyticSpace.ofMap (a.open_atlas U) b ((OpenExcision.hol A U).comp g)
  refine ⟨U,u,?_⟩
  rw [← stratum_source]
  exact AnalyticSpace.FibreDimension.onSet_analytic j (analytic_open h U) q

theorem stratum_analytic (a : Atlas A) (b : Atlas B) (g : Map A B f)
    (h : AnalyticSubset A E) (q : ℕ) : AnalyticSubset A (stratum A f E q) := by
  apply analytic_local
  intro x
  obtain ⟨V,_,p,t,s,_⟩ := b.small_stein (f x) ⊤ trivial
  refine ⟨pre f V,p,?_⟩
  rw [← stratum_target]
  exact stratum_small (a.open_atlas _) (b.open_atlas V) (sub_map g V) (analytic_open h _) q

theorem jump_analytic (a : Atlas A) (b : Atlas B) (g : Map A B f)
    (h : AnalyticSubset A E) (p : IsProperMap (fun x : E => f x.val))
    (s : ∀ y : Y, (E ∩ Fiber f y).Pairwise
      (fun x z => Disjoint (𝓝 x) (𝓝 z))) (q : ℕ) :
    AnalyticSubset B (jump A f E q) := by
  have c := stratum_analytic a b g h q
  have i : stratum A f E q ⊆ E := fun _ hx => hx.1
  apply remmert_separated g a b c
  · exact p.comp (Topology.IsClosedEmbedding.inclusion i (c.closed.preimage continuous_subtypeVal)).isProperMap
  intro y x hx z hz e
  exact s y ⟨i hx.1,hx.2⟩ ⟨i hz.1,hz.2⟩ e

theorem open_bound (a : Atlas A) (b : Atlas B) (g : Map A B f)
    (h : AnalyticSubset A E) (p : IsProperMap (fun x : E => f x.val))
    (s : ∀ y : Y, (E ∩ Fiber f y).Pairwise
      (fun x z => Disjoint (𝓝 x) (𝓝 z))) (q : ℕ) :
    IsOpen {y | Bounded A (E ∩ Fiber f y) q} := by
  have e : {y | Bounded A (E ∩ Fiber f y) q} = (jump A f E (q+1))ᶜ := by
    ext y
    exact (not_jump a f E y q).symm
  rw [e]
  exact (jump_analytic a b g h p s _).closed.isOpen_compl
end Oka.Grauert.LocalDimension
