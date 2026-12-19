module

public import ANNS.ChapterIII.SerreSheafFormula
public import ANNS.ChapterIII.VaryingBundle

/-! # ANNS III.2.121. The finite clopen partition by rank and integration duality on each piece -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace Serre

open Atlas HolBundle HolBundle.Presentation Dolbeault AnalyticGeometry
open ANNS.NonnegativeCohomology
open ANNS.ChapterII.Ringed.Descent.Frame
open scoped CousinData.Vector Bundle
variable {A : Atlas X} {x : X} {r s p q l : ℕ}
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
set_option maxHeartbeats 2150000

open GeometricDescent GeometricDescent.Locus
variable {M : Coefficients A} (h : Modules.FiniteLocallyFree M)

abbrev ranks := range (number (B := A.functions) h)

abbrev locus (i : ranks h) : Opens X := part (B := A.functions) h i.val

theorem cover : ⨆ i : ranks h, locus h i = ⊤ := by
  apply top_unique
  intro x _
  exact Opens.mem_iSup.mpr ⟨⟨number h x,x,rfl⟩,rfl⟩

theorem disjoint : Pairwise (fun i j ↦ Disjoint (locus h i) (locus h j)) :=
  fun _ _ ne ↦ Locus.disjoint (B := A.functions) h (fun he ↦ ne (Subtype.ext he))

abbrev restrict (i : ranks h) : Coefficients (A.openAtlas (locus h i)) :=
  (Varying.onOpen A (locus h i)).obj M

theorem restricted_rank (i : ranks h) : Modules.Rank (restrict h i) i.val :=
  (Varying.const_iff (A := A) h (locus h i) i.val).mpr le_rfl

variable [CompactSpace X]

theorem ranks_finite : (ranks h).Finite := by
  have he : IsLocallyConstant (number (B := A.functions) h) :=
    IsLocallyConstant.iff_isOpen_fiber.mpr (fun r ↦ (part (B := A.functions) h r).isOpen)
  exact (isCompact_range he.continuous).finite_of_discrete

theorem compact_locus (i : ranks h) : CompactSpace (locus h i) :=
  isCompact_iff_compactSpace.mp (clopen (B := A.functions) h i.val).isClosed.isCompact

variable [T2Space X] (b : A.Pure n)

def onLocus (i : ranks h) (q : ℕ) (hq : q ≤ n) :
    Group (A.openAtlas (locus h i)) (restrict h i) q ≃L[ℂ]
      StrongDual ℂ (Group (A.openAtlas (locus h i))
        (twist (Atlas.open_pure b (locus h i)) (restrict h i)) (n-q)) :=
  let _ := compact_locus h i
  forRank (Atlas.open_pure b (locus h i)) (restricted_rank h i) q hq

end Serre

end ANNS.ChapterIII.ComplexGeometry
