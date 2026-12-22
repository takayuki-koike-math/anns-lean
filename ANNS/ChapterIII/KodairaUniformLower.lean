module

public import ANNS.ChapterIII.KodairaTransfer

/-! # ANNS III.2.136. A common lower bound on every point of a compact set of centers -/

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


open Plurisubharmonic Plurisubharmonic.Strict Plurisubharmonic.PotentialCurrent
open ComplexTangent Levi Wirtinger Hypersurface
open MeasureTheory HodgeVolume PointBlowup Multiplier

namespace PolePatch

variable (P : PolePatch A n) {α : ℝ} {p y : X} {t : ℂ}


open Atlas.Pure
variable {b : A.Pure n} (g : Fundamental.Metric b)

open _root_.Metric

theorem plateau_lower (hp : p ∈ P.K) (ht : t ≠ 0) (hy : y ∈ P.W)
    (hc : 0 ≤ C) (ha : 0 ≤ α) :
    Lower (g.val y) (hessianAt b (P.weight α p t) y) C := by
  have hs := P.inside (P.plateau_in hy)
  apply P.in_patch g hp hs ht
  have he : dampedLog (P.χ ∘ P.d.symm) α (P.d p) t =ᶠ[𝓝 (P.d y)]
      fun w => α * logarithm (P.d p) t w := by
    filter_upwards [(P.d.tendsto_symm hs).eventually (P.opened.eventually_mem hy)] with w hw
    simp only [dampedLog,Function.comp_apply,P.plateau _ hw,one_pow,one_mul]
  rw [Strict.matrix,same_hessian he]
  exact nonnegative (log_levi_scaled _ _ ht ha) (g.in_frame P.chart (P.d.map_source hs)) hc

theorem uniform_lower (ha : 0 ≤ α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ P.K, ∀ t ∈ closedBall (0 : ℂ) 1, t ≠ 0 →
      ∀ y, Lower (g.val y) (hessianAt b (P.weight α p t) y) C := by
  have hK := P.centers.image_of_continuousOn (P.d.continuousOn.mono P.center_in)
  have hS := P.shell_compact.image_of_continuousOn (P.d.continuousOn.mono P.shell_in)
  have hs : P.d '' P.shell ⊆ P.d.target := (P.d.mapsTo.mono_left P.shell_in).image_subset
  have hw : ∀ w ∈ P.d '' P.shell,ContDiffAt ℝ ∞ (P.χ ∘ P.d.symm) w := by
    rintro _ ⟨u,hu,rfl⟩
    exact P.cutoff_chart (P.shell_in hu)
  have hg : ContinuousOn (b.matrixIn g.val P.d) (P.d '' P.shell) := by
    intro w wh
    exact (continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j =>
      (g.property.2 _ P.chart w (hs wh) i j).continuousAt).continuousWithinAt
  obtain ⟨C,hC,he⟩ := shell_lower hK hS (fun _ => P.separate) hw hg
    (fun _ hw => g.in_frame P.chart (hs hw)) α
  refine ⟨C,hC,fun x hx t ht ht' y => ?_⟩
  by_cases ho : y ∈ tsupport P.χ
  · by_cases hy : y ∈ P.W
    · exact P.plateau_lower g hx ht' hy hC ha
    exact P.in_patch g hx (P.inside ho) ht'
      (he _ ⟨y,⟨ho,hy⟩,rfl⟩ _ ⟨x,hx,rfl⟩ t ht)
  exact P.away g ho hC
end PolePatch

end KodairaEmbedding

end ANNS.ChapterIII.ComplexGeometry
