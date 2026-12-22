module

public import ANNS.ChapterIII.CurveResolveSupport
public import ANNS.ChapterIII.CompactSingularLocus

/-! # ANNS III.2.71–72. SNC after normalization of a reduced pure curve, including noncompact ones. -/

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

namespace Resolution

open LocRingSpC Modification Cartier Cartier.Pullback LocalEquation Fractions
open scoped nonZeroDivisors

variable {I : DefiningIdeal R}


set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5200
open Dimension
open scoped ENat
namespace Curve

variable (h : IsComplexManifold R) (b : PureDim R 1)

open Normalization CurveNormalization Reduction

variable (r : IsComplexSpace R) (hr : ComplexGeometry.Reduced R)
  (hd : ∀ z,localDim R z = 1)

include hd in
theorem smooth :
    IsComplexManifold (space r hr) ∧ PureDim (space r hr) 1 := by
  have hs := normalization_smooth r hr (fun z => (hd z).le)
  exact ⟨hs,Integration.pure_upstairs (modification r hr) hs (fun z => by simpa using hd z)⟩

include hd in
/-- On the normalization, all coherent ideals with dense unit locus
become divisorial with the original multiplicities. -/
theorem pull (hi : I.IsCoherent) (hc : Dense I.supportᶜ) :
    Principalized I (ν r hr) := by
  have he := extend_coherent (ν r hr) (source_complex r hr) hi
  obtain ⟨hs,hb⟩ := smooth r hr hd
  have hm : NonzeroOnComponents (extendIdeal (ν r hr) I) := by
    apply nonzero_of_dense hs
    rw [extend_support,← preimage_compl]
    exact (modification r hr).dense_preimage hc
  refine ⟨invertible hs hb he hm,?_⟩
  rw [← extend_support]
  exact (resolve hs hb he hm).principal.normal

include hd in
theorem normalize_singular : Principalized (singularIdeal R) (ν r hr) :=
  pull r hr hd (singular_coherent r) (by rw [singular_support r]; exact dense_outside r hr)

include hd in
/-- The geometric conclusion in III.2.72. This does not assert a factorization
of the normalization as a tower of blow-ups. -/
theorem remark_2_72 :
    IsComplexManifold (space r hr) ∧ Modification.Over (ν r hr) (singular R) ∧
      IsoOver (ν r hr) (smoothOpen R) ∧
      Crossings.Simple (space r hr) ((ν r hr).val.base ⁻¹' singular R) := by
  refine ⟨(smooth r hr hd).1,modification r hr,iso_regular (modification r hr),?_⟩
  have hs := (normalize_singular r hr hd).normal
  rwa [singular_support r] at hs

end Curve

end Resolution

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
