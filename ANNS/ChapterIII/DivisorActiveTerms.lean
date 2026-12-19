module

public import ANNS.ChapterIII.DivisorActive

/-! # ANNS III.2.98. Closedness, measure coefficients and positivity from exactly the contributing components -/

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

namespace Integration

open Reduction Modification Resolution Dimension LocRingSpC
attribute [local instance] OpenLift.incl_open
open scoped ENat

variable {p q : ℕ} {S : LocRingSpC} {π : T ⟶ R}

open Source
open scoped ComplexOrder

variable (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (C : Centers h a) (K : CompactExhaustion R.space)

namespace DivisorCurrent

open Weil (Divisor Component Effective meeting on_compact)
open ManifoldExteriorDerivative
open scoped BoundedContinuousFunction

variable {h a C K} {D : Divisor R} {F : Family h a C K ((n-1)*2)}

open scoped ComplexOrder

theorem closed_zero (r : ℕ) : Closed h a C K r 0 := by
  cases r with
  | zero => exact True.intro
  | succ r =>
    let := h.hausdorff
    let := a.charted
    let := a.real ∞
    exact fun d ↦ map_zero (currentD (p := r) C K d)

theorem Active.closed (hf : Active D F) : Closed h a C K ((n-1)*2) (F.total D) := by
  apply F.total_closed
  intro P
  rcases hf P with hi|ho
  · exact hi.closed
  rw [ho.2]
  exact closed_zero _

theorem Active.bidegree (hf : Active D F) (hn : 0 < n) :
    PureCurrent h a C K 1 1 ((n-1)*2) (F.total D) := by
  apply F.total_type D (by omega)
  intro P
  rcases hf P with hi|ho
  · simpa only [show n - (n - 1) = 1 by omega] using hi.bidegree
  rw [ho.2]
  exact ⟨by omega,fun _ _ _ _ _ _ ↦ rfl⟩

theorem Active.measures (hf : Active D F) :
    MeasureCoefficients h a C K (⋃ P,⋃ (_ : D.val P ≠ 0),regularPart R P.val) ((n-1)*2)
      (F.total D) := by
  apply F.total_measures D (U := fun P ↦ regularPart R P.val)
  intro P
  rcases hf P with hi|ho
  · exact hi.measures
  rw [ho.2]
  exact fun _ ↦ ⟨0,Submodule.zero_mem _,fun _ _ ↦ rfl⟩

theorem Active.positive (hf : Active D F) (hd : Effective D) :
    PositiveCurrent h a C K (n-1) (F.total D) := by
  apply Family.positive D F hd
  intro P
  rcases hf P with hi|ho
  · exact hi.positive
  rw [ho.2]
  exact fun _ _ ↦ le_rfl

theorem Active.weak (hf : Active D F) (hd : Effective D)
    (f : Test h a C K ((n-1)*2)) (he : Weak h a C (n-1) f.val) :
    0 ≤ F.total D f := by
  apply F.nonnegative D hd
  intro P
  rcases hf P with hi|ho
  · exact hi.weak f he
  rw [ho.2]
  exact le_rfl

end DivisorCurrent

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
