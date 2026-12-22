module

public import ANNSUedaBridge.LocalEquationPower

/-! # ANNS IV.2.27. Unique local quotients glue even across singular points. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 110000
set_option Elab.async false

open Ueda Ueda.Geometry Ueda.Formal
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.GermCohomology
open Line.InfinitesimalLayer AnalyticGerm FormalCoefficient Logarithmic
open scoped ContDiff Manifold Topology
attribute [local instance] ANNS.ChapterII.OrderedCech.has_ext
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X]
    {C : Set X} {U V : Opens X} {x : X} {m n : ℕ}

open Functions
namespace Division
variable {J : Type} {Ω : Set X} (A : Cover C J Ω) (i : J) (hU : (U : Set X) ⊆ A.domain i)

include hU in
theorem global_division (h : interior C = ∅)
    (f : X → ℂ) (hf : ContMDiffOn 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ f U)
    (hd : ∀ x ∈ C,∀ (hx : x ∈ U),
      Main.scalarPointGerm U U.isOpen f hf x hx ∈ ideal C x ^ n) :
    ∃ b : space U,∀ y (hy : y ∈ U),f y = (A.coord i y)^n * ev y hy b := by
  classical
  choose W hp hs b hb he using local_division A i hU f hf hd
  have unique (a c : U) (y : X) (ha : y ∈ W a) (hc : y ∈ W c) : b a y = b c y := by
    let q := hU (hs a ha)
    let r := Main.scalarPointGerm (W a) (W a).isOpen (b a) (hb a) y ha
    let s := Main.scalarPointGerm (W c) (W c).isOpen (b c) (hb c) y hc
    have eq : r = s := by
      apply cancel (cancel_germ h A i y q) n
      apply Subtype.ext
      apply Filter.Germ.coe_eq.mpr
      rw [nhdsSet_singleton]
      filter_upwards [(W a).isOpen.mem_nhds ha,(W c).isOpen.mem_nhds hc] with z h1 h2
      exact (he a z h1).symm.trans (he c z h2)
    exact congrArg (AnalyticGerm.eval y) eq
  let g : X → ℂ := fun x => if hx : x ∈ U then b ⟨x,hx⟩ x else 0
  have hg : ContMDiffOn 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ g U := by
    intro x hx
    let a : U := ⟨x,hx⟩
    have hnear := (W a).isOpen.mem_nhds (hp a)
    apply ContMDiffAt.contMDiffWithinAt
    apply ((hb a).contMDiffAt hnear).congr_of_eventuallyEq
    filter_upwards [hnear] with y hy
    have hu := hs a hy
    exact (dite_eq_left hu).trans (unique ⟨y,hu⟩ a y (hp _) hy)
  refine ⟨ofFunction U g hg,fun y hy => ?_⟩
  change f y = (A.coord i y)^n * g y
  rw [show g y = b ⟨y,hy⟩ y from dite_eq_left hy]
  exact he ⟨y,hy⟩ y (hp _)

end Division

end
end ANNS.ChapterIV.JetTopology
