module

public import Oka.NormalizeLiftPoint

/-! All weak coordinates along the lift are holomorphic, giving continuity of the resulting point map. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Second FiniteMap
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [NormedAddCommGroup W] [NormedSpace ℂ W]
variable {Z : Set V} {T : Set W} {u : X → V} {v : V → X}
variable {I : Type} [Fintype I]
variable {z w : Branch A}
variable {P Q : Opens (Branch A)}
variable {G : I → X → ℂ} {a : Functions X} {b : Branch A → ℂ}
variable {j : TopCat.of Y ⟶ TopCat.of X} {q : Y}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable (a : Atlas A) (c : Atlas B) (u : Grauert.Map B A j)
variable (d : Dense (normalPart A j)) (n : Normal B)

theorem liftPoint_val (h : Weak A (j q) f) :
    Tendsto (partialLiftValue a j f) (𝓝[normalPart A j] q)
      (𝓝 ((liftPoint a c u d n q).val f)) := by
  have k : Weak A (liftPoint a c u d n q).base f := by rwa [liftPoint_base]
  exact (continuous_val k).tendsto.comp (liftPoint_limit a c u d n q)

theorem liftPoint_hol (h : Weak A (j q) f) :
    Hol B q (fun y => (liftPoint a c u d n y).val f) := by
  obtain ⟨g,hg,e⟩ := partialLift_extend a c u d (n q) h
  apply hg.congr
  filter_upwards [hg.near,(j.hom.continuous.tendsto q).eventually h.near,
    (eventually_nhdsWithin_iff.mp e).eventually_nhds] with y hy k he
  have := mem_closure_iff_nhdsWithin_neBot.mp (d y)
  exact tendsto_nhds_unique
    ((hy.continuousAt.mono_left nhdsWithin_le_nhds).congr'
      (eventually_nhdsWithin_iff.mpr he)) (liftPoint_val a c u d n k)

theorem liftPoint_cont : Continuous (liftPoint a c u d n) := by
  apply continuous_iff_continuousAt.mpr
  intro q
  apply tends_to_branch
  · simp only [liftPoint_base]
    exact j.hom.continuous.tendsto _
  intro f hf
  rw [liftPoint_base] at hf
  exact (liftPoint_hol a c u d n hf).continuousAt
end Oka.Grauert.Normalize
