module

public import Oka.GenerationInterpolation

/-! The hull of any closed analytic subset of a holomorphically convex space is its saturation for the Remmert reduction. This also determines exactly where its ideal generates outside the subset. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Generation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Remmert
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y} {f : TopCat.of X ⟶ TopCat.of Y}
variable {Z K : Set X} {x : X} {U P : Opens X} {h : Z → ℂ}

def saturated (A : Functions X) (Z : Set X) :=
  Convexity.point A ⁻¹' (Convexity.point A '' Z)

theorem subset_hull : saturated A Z ⊆ A.hull Z := by
  rintro x ⟨y,hy,e⟩
  exact ((Convexity.same A y x).mp e).hull hy

theorem outside_hull (s : Separates A Z x) : x ∉ A.hull Z := by
  obtain ⟨t,ht,k⟩ := s
  intro hx
  exact k (norm_le_zero_iff.mp (hx t 0 (fun y hy => by
    rw [show A.val t y = 0 from ht ⟨y,trivial⟩ hy,norm_zero])))

variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable (a : Atlas A) (d : Convexity.Convex A) (hz : AnalyticSubset A Z)
include a hz

theorem stein_separates (H : IsStein A) (hx : x ∉ Z) : Separates A Z x :=
  separates (unthick A) hz.closed hx (generated_of_epi
    (H.theoremA (a.ideal_coherent hz)) x)

include d

theorem projected : AnalyticSubset (Convexity.functions d a) (Convexity.point A '' Z) := by
  have := Convexity.locally_compact d
  have := Convexity.countable d
  exact remmert_on_subset (Convexity.projection d a) a (Convexity.atlas d a) hz
    ((Convexity.proper d).comp hz.closed.isClosedEmbedding_subtypeVal.isProperMap)

theorem separates_iff : Separates A Z x ↔ x ∉ saturated A Z := by
  refine ⟨fun h k => outside_hull h (subset_hull k),?_⟩
  have := Convexity.locally_compact d
  have := Convexity.countable d
  intro e
  obtain ⟨s,hs,he⟩ := stein_separates (Convexity.atlas d a) (projected a d hz)
    (Convexity.stein d a) (x := Convexity.point A x) e
  let g := Convexity.projection d a
  refine ⟨SteinFactor.pullGlobal g s,?_,fun k =>
    he ((SteinFactor.val_pull g s x).symm.trans k)⟩
  intro y hy
  exact (SteinFactor.val_pull g s y.val).trans (hs ⟨Convexity.point A y.val,trivial⟩
    (mem_image_of_mem _ hy))

theorem hull : A.hull Z = saturated A Z :=
  Subset.antisymm (fun _ hx => Classical.byContradiction fun e =>
    outside_hull ((separates_iff a d hz).mpr e) hx) subset_hull

theorem analytic_hull : AnalyticSubset A (A.hull Z) := by
  rw [hull a d hz]
  have := Convexity.locally_compact d
  have := Convexity.countable d
  exact analytic_preimage (Convexity.projection d a) (projected a d hz)

theorem ideal_hull {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)} (T : Thickening R A)
    (hx : x ∉ Z) :
    Generated (ideal T Z) x ↔ x ∉ A.hull Z := by
  rw [hull a d hz,ideal_iff T a hz.closed hx,separates_iff a d hz]
end Oka.Grauert.Generation
