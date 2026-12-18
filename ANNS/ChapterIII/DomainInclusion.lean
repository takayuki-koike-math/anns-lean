module

public import ANNS.ChapterIII.OpenSmoothLocus
public import ANNS.ChapterIII.DomainParametrization

/-! # ANNS III.2.44. Open Euclidean coordinates and regularity of a reduced subspace -/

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
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Euclidean

open Atlas Oka.AnalyticSheaf
open scoped HolStalk

variable {p : D} {S Y : Set D} {W : Opens D}

open SmoothLocus Parametrization

theorem restrict_regular (D : Opens (H n)) : (domain D).Regular (plain n) Subtype.val :=
  fun p ↦ regular_plain.mpr (domain_val D p)

def incl (D : Opens (H n)) : model D ⟶ (plain n).object := morphism (restrict_regular D)

instance incl_open (D : Opens (H n)) : LocallyRingedSpace.IsOpenImmersion (incl D).val := by
  apply Atlas.immersion (restrict_regular D) D.isOpen.isOpenEmbedding_subtypeVal
  intro p g h
  exact plain_iff.mpr ((domain_iff (u := g) fun _ ↦ rfl).mp h)

theorem at_open {z : H n} {T : Set (H n)} (hz : z ∈ D) :
    At (plain n).object T z m ↔ At (model D) (Subtype.val ⁻¹' T) ⟨z,hz⟩ m :=
  SmoothLocus.open_iff (R := model D) (x := (⟨z,hz⟩ : D)) (incl D) T

theorem at_ambient (p : D) (S : Set D) :
    At (plain n).object (ambient S) p.val m ↔ At (model D) S p m := by
  rw [at_open p.property,show Subtype.val ⁻¹' ambient S = S from
    Set.ext fun y ↦ image_mem y]

end Euclidean

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
