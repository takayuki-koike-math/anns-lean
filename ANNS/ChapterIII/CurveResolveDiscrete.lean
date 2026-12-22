module

public import ANNS.ChapterIII.CurveResolveNormalization
public import ANNS.ChapterIII.RegularSingularDrop

/-! # ANNS III.2.71–72. Discrete centers on reduced curves and compactness of their supports. -/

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

open Reduction Normalization CurveNormalization Integration

variable (r : IsComplexSpace R) (hr : ComplexGeometry.Reduced R) (hd : ∀ z,localDim R z ≤ 1)

include r hd in
theorem thin (ha : AnalyticSubset R A) (hc : Dense Aᶜ) :
    _root_.IsDiscrete A ∧ Smooth R A := by
  obtain ⟨he,hk,hk',_⟩ := canonical r ha
  have h0 (y : (subspace R A).space) : localDim (subspace R A) y = 0 := by
    have hz := (RegularIntegration.closed_drop r ha hc y).trans (hd _)
    obtain ⟨d,hw⟩ := local_finite hk y
    rw [hw,← Nat.cast_succ] at hz
    have ht : d.succ ≤ 1 := by exact_mod_cast hz
    rw [hw,show d = 0 by omega,Nat.cast_zero]
  have ht : DiscreteTopology (subspace R A).space :=
    discreteTopology_iff_isOpen_singleton.mpr fun y => (zero_iff_isolated hk y).mp (h0 y)
  have hi : _root_.IsDiscrete (vanishing R A).support :=
    isDiscrete_iff_discreteTopology.mpr ht
  refine ⟨he ▸ hi,ha,?_⟩
  intro x hx
  let y : (subspace R A).space := ⟨x,he.ge hx⟩
  have hs := Integration.smooth_zero hk hk' h0
  refine ⟨0,y,rfl,?_⟩
  exact (Dimension.smooth_iff hs.chart y).mp (by simpa using h0 y)

include r hr hd in
theorem centers : _root_.IsDiscrete (singular R) ∧ Smooth R (singular R) :=
  thin r hd (theorem_2_52 r).2.1 (dense_outside r hr)

include r hr hd in
theorem finite_centers {K : Set R.space} (hc : IsCompact K) :
    (K ∩ singular R).Finite :=
  (hc.inter_right (singular_closed R)).finite ((centers r hr hd).1.mono inter_subset_right)

end Curve

end Resolution

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
