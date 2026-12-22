module

public import ANNS.ChapterIII.SiuWeightCriterion
public import ANNS.ChapterIII.NadelPsh
public import ANNS.ChapterIII.SpaceZeroSets

/-! # ANNS III.2.103. The nonintegrability locus is the support of the quotient by the multiplier ideal. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2490000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.SiuLevels

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
open Set Filter Function
open scoped Topology Manifold ContDiff Classical ENNReal 
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ComplexTangent
open ANNS.ChapterIII.Plurisubharmonic LelongNumber
open MeasureTheory WeightedIntegral
open ComplexGeometry.Multiplier ComplexGeometry.HodgeVolume
open ComplexGeometry.AnalyticGeometry
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {n k : ℕ}
    {D : Opens (H n)} {u : H n → WithBot ℝ} {φ : H n → EReal}
    {c : ℝ} {x : H n}

section
variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {ψ : X → EReal} {p : X}

/-- The stalk is the unit ideal exactly where the local integral for 1 is finite. -/
theorem unit_at (A : Atlas X) (ha : Admissible μ ψ) :
    (ideal A ha).atPoint p = ⊤ ↔ Near μ ψ (fun _ => 1) p := by
  let s : A.Ring ⊤ := 1
  have he : Atlas.extend s = fun _ => 1 := by
    funext y
    exact Atlas.extend_eq s ⟨y,trivial⟩
  have hg := at_germ (A := A) ha s (show p ∈ (⊤ : Opens X) from trivial)
  rw [he] at hg
  have hs : A.object.space.presheaf.germ ⊤ p trivial s = 1 := map_one _
  rw [hs] at hg
  exact (Ideal.eq_top_iff_one _).trans hg

theorem psh_support [SigmaCompactSpace X] {b : A.Pure n} (g : Fundamental.Metric b)
    {w : X → WithBot ℝ} (h : A.PshOn w univ) :
    A.AnalyticSubset {p | ¬ Near (dV g) (extended ∘ w) (fun _ => 1) p} := by
  have hs : (pshIdeal (dV g) h).support =
      {p : X | ¬ Near (dV g) (extended ∘ w) (fun _ => 1) p} := by
    ext p
    exact not_congr (unit_at A (psh_admissible _ h))
  have ht := analytic_support (pshIdeal (dV g) h)
    ((DefiningIdeal.finite_iff _).mpr (finite_psh g h))
  rw [hs] at ht
  exact (atlas_iff A).mp ht

end

theorem domain_psh (h : Psh D u) :
    (Atlas.domain D).PshOn (u ∘ Subtype.val) univ := by
  intro p _
  refine ⟨(D : Set (H n)),D.isOpen,p.property,h.congr D.isOpen ?_⟩
  intro z hz
  exact (congrArg (fun y : D => u y.val) (Atlas.subchart_symm D p ⟨z,hz⟩)).symm

end ANNS.ChapterIII.SiuLevels


