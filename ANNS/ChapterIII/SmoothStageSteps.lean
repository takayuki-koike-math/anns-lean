module

public import ANNS.ChapterIII.SmoothStageManifold

/-! # ANNS III.2.71–72. Dimension over the regular locus for any finite sequence -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1930000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.RegularCenter

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC} {n m : ℕ}
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
open PointBlowup ANNS.ChapterIII.ComplexTangent
open QuotientCoherence (germAt germAt_res)
open LocalCoordinates IsLocalRing
open scoped nonZeroDivisors
attribute [local instance] OpenLift.incl_open
variable {Ω : Opens (H m)} {D : Opens (H (n+1))} {p : D}
    {x : R.space} {y : T.space} {U V : Opens R.space}

open ANNS.ChapterIII.Coherence
variable {I : DefiningIdeal R}

open Atlas ChartModel
variable {Z : Set R.space} {r : ℕ}

open AnalyticGeometry.Codimension Crossings

open Adapted OpenRestriction
open StrictBlowup.Product
attribute [local instance] Form.immersion IdentityGluing.Square.immersion
variable {π : T ⟶ R} {ρ : S ⟶ L}

theorem stage_at (a : Stage π Z) (ht : ModeledAt R (π.val.base y) n) :
    ModeledAt T y n := by
  obtain ⟨b,rfl⟩ := ht.patch
  obtain ⟨S,ρ,s,⟨D⟩⟩ := restrict_stage b.i a
  obtain ⟨z,hz⟩ := D.above (x := y) ⟨b.center,b.atCenter⟩
  have ht : ModeledAt S z b.dim := by
    rcases s with e|e
    · exact (away_iff e.away (notMem_empty _)).mpr (model_pure _ _)
    exact (dimension (example_2_3_domain b.V) e z).mpr (model_pure _ _)
  exact Eq.mp (congrArg (fun p => ModeledAt T p b.dim) hz) (ht.open_image D.lift)

theorem steps_at (a : Steps π Z r) (ht : ModeledAt R (π.val.base y) n) :
    ModeledAt T y n := by
  induction a with
  | iso e => exact (away_iff e.away (notMem_empty _)).mpr ht
  | single b _ => exact stage_at b ht
  | comp _ _ hf hg => exact hg (hf ht)

theorem steps_space (a : Steps π Z r) : IsComplexSpace T := by
  induction a with
  | iso e => exact e.source
  | single b _ => exact b.over.source
  | comp _ _ _ hg => exact hg

theorem steps_manifold (h : IsComplexManifold R) (a : Steps π Z r) : IsComplexManifold T :=
  ⟨(steps_space a).hausdorff,(steps_space a).countable,
    fun _ => ⟨_,steps_at a (h.chart.at_dimension _)⟩⟩

theorem steps_pure (h : PureDim R n) (a : Steps π Z r) : PureDim T n :=
  fun _ => steps_at a (h _)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.RegularCenter
