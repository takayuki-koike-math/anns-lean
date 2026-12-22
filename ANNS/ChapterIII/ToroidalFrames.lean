module

public import ANNS.ChapterIII.ToroidalTrivialization
public import ANNS.ChapterIII.ToroidalThetaFactors

/-! # ANNS III.2.202. Trivializations of arbitrary analytic line bundles on the logarithm cover -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5800
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Set Filter Function Metric ANNS Topology
open scoped Topology Classical Real
namespace ANNS.ChapterIII.Kazama.Toroidal

open Suspension
open Pluriharmonic.Punctured (τ τ_ne_zero branch branch_analytic branch_exp)

variable {a : ℂ} {θ : ℝ} {x y : E} {f g : E → ℂ}

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open ComplexGeometry ComplexTangent ComplexGeometry.AnalyticGeometry HolBundle
open Picard (Classes Z O c1 picIso c1_iff toPic)
attribute [local instance] OrderedCech.has_ext


namespace Multipliers
variable {X : Type} [TopologicalSpace X] {B : Atlas X} {I J : Type} {U : I → Opens X}
  {V : J → Opens X} {W D : Opens X} {z : X}
open FiberExpansion


variable {R : Windows a} {U : I → Opens (Space R θ)} {V : J → Opens (Space R θ)}


def upstairsOpen (R : Windows a) (θ : ℝ) (W : Opens (Space R θ)) : Opens (whole 2) :=
  ⟨(proj R θ ∘ pairChart) ⁻¹' W,W.isOpen.preimage
    ((proj_quotient R θ).continuous.comp pairChart.continuous)⟩

def upstairsCover (U : I → Opens (Space R θ)) := fun i => upstairsOpen R θ (U i)

theorem cover_above (hu : iSup U = ⊤) : iSup (upstairsCover U) = ⊤ := by
  apply top_unique
  intro z _
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (show proj R θ (pairChart z) ∈ iSup U by rw [hu]; trivial)
  exact Opens.mem_iSup.mpr ⟨i,hi⟩

variable (C : Cycle (structureAtlas R θ) U)

def Cycle.up : Cycle (affine 2) (upstairsCover U) where
  t i j z := C.t i j (proj R θ (pairChart z))
  unit i j := {
    hol := fun z hz => by
      apply (pair_good _ _).mpr
      apply ((good_proj R θ _ _).mp ((C.unit i j).hol _ hz)).congr
      filter_upwards with x
      simp only [comp_apply,Homeomorph.apply_symm_apply]
    nz := fun _ hx => (C.unit i j).nz _ hx }
  triple i j k _ hi hj hk := C.triple i j k _ hi hj hk

structure Frames where
  t : I → E → ℂ
  hol : ∀ i x,proj R θ x ∈ U i → AnalyticAt ℂ (t i) x
  nz : ∀ i x,proj R θ x ∈ U i → t i x ≠ 0
  change : ∀ i j x,proj R θ x ∈ U i → proj R θ x ∈ U j →
    t j x = C.t i j (proj R θ x) * t i x

theorem Cycle.frames (hu : iSup U = ⊤) : Nonempty (Frames C) := by
  obtain ⟨s,h,e⟩ := C.up.trivialize (cover_above hu) (units_vanish 2)
  have key (i : I) (x : E) (hx : proj R θ x ∈ U i) : pairChart.symm x ∈ upstairsCover U i := by
    change proj R θ (pairChart (pairChart.symm x)) ∈ U i
    rwa [Homeomorph.apply_symm_apply]
  refine ⟨fun i => s i ∘ pairChart.symm,fun i x hx => ?_,
    fun i x hx => (h i).nz _ (key i x hx),fun i j x hi hj => ?_⟩
  · have q := (pair_good _ _).mp ((h i).hol _ (key i x hx))
    rwa [Homeomorph.apply_symm_apply] at q
  have q := e i j _ (key i x hi) (key j x hj)
  simp only [up,Homeomorph.apply_symm_apply] at q
  exact q

end Multipliers

end ANNS.ChapterIII.Kazama.Toroidal
