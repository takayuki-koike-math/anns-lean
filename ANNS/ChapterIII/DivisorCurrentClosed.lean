module

public import ANNS.ChapterIII.DivisorCurrentSupport

/-! # ANNS III.2.98. The locally finite divisor sum of closed currents is closed, and effective sums are positive -/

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

namespace Family

variable {h a C K} (F : Family h a C K k) (D : Divisor R)

theorem total_closed (he : ∀ P,Closed h a C K k (F.term P)) :
    Closed h a C K k (F.total D) := by
  cases k with
  | zero => exact True.intro
  | succ k =>
    let := h.hausdorff
    let := a.charted
    let := a.real ∞
    intro q
    apply ContinuousLinearMap.ext
    intro f
    let g := testDCLM (p := k) C K f
    rw [currentD_apply,F.finite_sum D g (carrier h a C K g).isCompact (Subset.refl _),
      Finset.mul_sum]
    apply Finset.sum_eq_zero
    intro P _
    have ht := DFunLike.congr_fun (he P q) f
    rw [currentD_apply] at ht
    rw [mul_left_comm]
    exact mul_eq_zero_of_right _ ht

open scoped ComplexOrder

theorem nonnegative (hd : Effective D) (f : Test h a C K k)
    (ht : ∀ P,0 ≤ F.term P f) : 0 ≤ F.total D f := by
  rw [F.finite_sum D f (carrier h a C K f).isCompact (Subset.refl _)]
  refine Finset.sum_nonneg (fun P _ ↦ mul_nonneg ?_ (ht P))
  exact (Positivity.nonneg_iff_coeff _).mpr ⟨(D.val P : ℝ),by exact_mod_cast hd P,by simp⟩

theorem positive (G : Family h a C K (p * 2)) (hd : Effective D)
    (ht : ∀ P,PositiveCurrent h a C K p (G.term P)) :
    PositiveCurrent h a C K p (G.total D) :=
  fun f hf ↦ G.nonnegative D hd f (fun P ↦ ht P f hf)

end Family

end DivisorCurrent

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
