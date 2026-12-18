module

public import ANNS.ChapterIII.PointBlowupPowers

/-! # ANNS III.2.70. Identification of the target with a chart atlas does not affect the order test. -/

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

namespace Modification

open LocRingSpC

attribute [local instance] OpenLift.incl_open

variable {S L : LocRingSpC} {φ : T ⟶ R} {ψ : S ⟶ T}

open Components Dimension

open Cartier Cartier.Pullback

variable {h : IsComplexManifold R} {k : IsComplexManifold T}

open ANNS.ChapterIII.VanishingOrder IsLocalRing Twist Along
open scoped ENat

variable {E : Set T.space} {I : DefiningIdeal R} {L : Cartier.Divisor R} {F : Cartier.Divisor T}

theorem Reflects.post {Z : Set S.space} {p : T.space} (a : Reflects ψ Z p)
    (e : Function.Bijective (sharp φ p)) : Reflects (ψ ≫ φ) Z (φ.val.base p) := by
  intro I m hm
  have h : (extendIdeal φ I).atPoint p ≤ maximalIdeal (LocalRing T p) ^ m := by
    apply a
    intro y hy
    rw [extended_stalk,Ideal.map_map,← sharp_comp]
    exact hm y hy
  rw [extended_stalk] at h
  intro z hz
  rw [← le_pointOrder,← pointOrder_equiv (RingEquiv.ofBijective (sharp φ p) e),le_pointOrder]
  exact h (Ideal.mem_map_of_mem _ hz)

open PointBlowup

theorem reflects_blowdown (h : IsComplexManifold R) (hp : h.chart.dimension x = n+1) :
    Reflects (blowdown h hp) ((blowdown h hp).val.base ⁻¹' {x}) x := by
  let := h.hausdorff
  let f := h.chart.identification.hom
  have := iso_open h.chart.identification
  exact (reflects_point (origin h hp)).post (φ := f) (openStalk f x).bijective

end Modification

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
