module

public import Oka.AnalyticDimensionDenseParts
public import Oka.AnalyticDimensionEquidimensional

/-! A local dimension comparison to an upper semicontinuous target extends from a dense subset. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticDimension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing Normalize AnalyticGerm AnalyticSets
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y} {x p : X} {y : Y}
variable {E F K : Set X} {U : Opens X}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable {d n : ℕ}
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable {D : Set Y} {V : Opens Y} {f : TopCat.of X ⟶ TopCat.of Y}

omit [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem dense_comparison (a : Atlas A) (b : Atlas B) (h : AnalyticSubset A E)
    (e : AnalyticSubset B D) (i : MapsTo f E D) (g : closure (E ∩ K) = E)
    (l : ∀ x ∈ E ∩ K, localDim A E x ≤ localDim B D (f x)) (hp : p ∈ E) :
    localDim A E p ≤ localDim B D (f p) := by
  obtain ⟨n,v⟩ := localDim_finite b (i hp)
  rw [v,through_iff a h]
  intro F c u x hx
  obtain ⟨d,t⟩ := PureDim.of_irreducible a c.1.1 c.1.2.1
  have hd : (⊥ : WithBot ℕ∞) < d := by
    exact WithBot.bot_lt_coe _
  have j : F ∩ K ⊆ f ⁻¹' locus B D d := by
    rintro z ⟨hz,k⟩
    have s := c.1.2.2 hz
    exact ⟨i s,(t z hz).symm.le.trans ((localDim_mono A
      (Eventually.of_forall fun _ w => c.1.2.2 w)).trans (l z ⟨s,k⟩))⟩
  have m := closure_minimal j ((locus_analytic b e hd).closed.preimage f.hom.continuous)
  rw [dense_on_component a h g c] at m
  exact (t x hx).le.trans ((m u).2.trans v.le)

theorem dense_discrete (a : Atlas A) (b : Atlas B) (u : Map A B f)
    (h : AnalyticSubset A E) (e : AnalyticSubset B D) (i : MapsTo f E D)
    (g : closure (E ∩ K) = E)
    (l : ∀ x ∈ E ∩ K, ∀ᶠ z in 𝓝 x, z ∈ E → f z = f x → z = x) (hp : p ∈ E) :
    localDim A E p ≤ localDim B D (f p) :=
  dense_comparison a b h e i g (fun _ hx => discrete_le a b u h e hx.1 i (l _ hx)) hp
end Oka.Grauert.AnalyticDimension
