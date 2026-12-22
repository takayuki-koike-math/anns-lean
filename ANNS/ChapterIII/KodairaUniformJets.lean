module

public import ANNS.ChapterIII.KodairaUniformLower
public import ANNS.ChapterIII.KodairaPoleLimit

/-! # ANNS III.2.136. Simultaneous interpolation for all sufficiently high powers on a pure positive-dimensional base -/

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

variable [T2Space X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {b : A.Pure (n+1)} (g : Fundamental.Metric b)

open PolePatch

theorem has_poles (j : ℕ) : ∃ D,HasPoles g j D := by
  let α : ℝ := ((n+1 : ℕ) : ℝ) + (j : ℝ)
  have ha : 0 ≤ α := by unfold α; positivity
  choose P hP using fun x => PolePatch.exists_at b x
  choose C hC he using fun x => (P x).uniform_lower g ha
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover
    (fun x => interior (P x).K) (fun _ => isOpen_interior)
    (fun x _ => mem_iUnion.mpr ⟨x,hP x⟩)
  refine ⟨∑ x ∈ s,C x,fun p => ?_⟩
  obtain ⟨x,hx,hi⟩ := mem_iUnion₂.mp (hs (mem_univ p))
  have hp : p ∈ (P x).K := interior_subset hi
  obtain ⟨c,hc⟩ := (P x).local_model hp j
  refine ⟨n,c,(P x).weight α p 0,hc,fun _ hne =>
    ((P x).regular hp (Or.inr hne) α).continuousAt,⟨?_⟩⟩
  exact {
    seq i := (P x).weight α p (step i)
    integrable := (P x).weight_integrable hp α
    smooth i := (P x).smooth_weight hp (step_ne i) α
    decreases := (P x).decreasing ha p
    limit := (P x).limit_ae g hp α
    lower i y := (he x p hp (step i) (step_small i) (step_ne i) y).mono
      (g.property.1 y).posSemidef (Finset.single_le_sum (fun z _ => hC z) hx)
  }

omit [MeasurableSpace X] [BorelSpace X] in
/-- Both surjections of (191) on a compact manifold of fixed dimension ≥ 1.
The same exponent works for all first jets and all pairs, including arbitrarily close pairs. -/
theorem formula_191_positive (b : A.Pure (n+1)) (L : HolBundle.Object A 1)
    (h : L.data.Metric) (hp : h.IsPositive) :
    ∃ m₀ : ℕ,∀ m ≥ m₀,Interpolates (HolBundle.Line.power L m) := by
  let _ := borel X
  let _ : BorelSpace X := ⟨rfl⟩
  exact interpolation_of_poles L h hp b (has_poles _ 0) (has_poles _ 1)

end KodairaEmbedding

end ANNS.ChapterIII.ComplexGeometry
