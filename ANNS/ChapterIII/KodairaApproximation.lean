module

public import ANNS.ChapterIII.KodairaTwistedLower

/-! # ANNS III.2.136. Addition of singular corrections and their smooth approximants -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Filter Set
open scoped Topology Classical


namespace KodairaEmbedding

open RankDescent Descent ANNS.ChapterII.Ringed.Descent.Frame
open Modules MonoidalCategory HolBundle
open scoped TensorProduct
set_option maxRecDepth 4096
set_option backward.defeqAttrib.useBackward true


open HolBundle.Presentation ANNS.ChapterII.Ringed.BundleSections
open ComplexTangent Bundle Atlas
open scoped CousinData.Vector Bundle
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r n m : ℕ} {U V T : Opens X}
    {x : X} {ι : Type}


open Hodge OneOne Bidegree.FiberHodge
open scoped ComplexOrder ContDiff Matrix
variable {G R : OneOne.Mat n} {C D : ℝ}


open MeasureTheory HodgeVolume PointBlowup Multiplier
variable [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    {b : A.Pure n} {g : Fundamental.Metric b} {u v : X → ℝ}


structure Approximates (g : Fundamental.Metric b) (C : ℝ) (u : X → ℝ) where
  seq : ℕ → X → ℝ
  integrable : ∀ (M : HolBundle.Object A 1) (d : M.data.Display),
    LocallyIntegrableOn (u ∘ d.e.symm) d.domain volume
  smooth : ∀ i,A.RealCOn ∞ (seq i) univ
  decreases : Antitone seq
  limit : ∀ᵐ y ∂dV g,Tendsto (fun i => seq i y) atTop (𝓝 (u y))
  lower : ∀ i y,Lower (g.val y) (hessianAt b (seq i) y) C

def Approximates.add (a : Approximates g C u) (d : Approximates g D v) :
    Approximates g (C+D) (u+v) where
  seq i := a.seq i + d.seq i
  integrable M f := (a.integrable M f).add (d.integrable M f)
  smooth i x _ := by
    have h := a.smooth i x trivial
    have k := d.smooth i x trivial
    unfold RealCAt RealCIn at *
    exact h.add k
  decreases _ _ hij x := add_le_add (a.decreases hij x) (d.decreases hij x)
  limit := by
    filter_upwards [a.limit,d.limit] with y hy hz
    exact hy.add hz
  lower i x := by
    rw [hessian_add b (a.smooth i) (d.smooth i)]
    exact (a.lower i x).add (d.lower i x)

def Approximates.metric (a : Approximates g C u) (M : HolBundle.Object A 1)
    (h : M.data.Metric) : M.data.SingularMetric :=
  LineWeights.singular h u (a.integrable M)

theorem Approximates.increases (a : Approximates g C u) (M : HolBundle.Object A 1)
    (h : M.data.Metric) :
    IncreasesTo g (fun i => LineWeights.shift h (a.smooth i)) (a.metric M h) :=
  LineWeights.antitone_convergence g h a.smooth (a.integrable M) a.decreases a.limit

def HasPoles (g : Fundamental.Metric b) (j : ℕ) (C : ℝ) : Prop :=
  ∀ x : X, ∃ (l : ℕ) (c : Center A x l) (u : X → ℝ), LogPole c j u ∧
    (∀ y ≠ x,ContinuousAt u y) ∧ Nonempty (Approximates g C u)
end KodairaEmbedding

end ANNS.ChapterIII.ComplexGeometry
