module

public import ANNS.ChapterIII.EvenHolomorphicCover

/-! # ANNS III.2.42. The square map is proper and has two sheets off zero and a single point over zero -/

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

namespace Atlas

variable {A : Atlas X} {B : Atlas Y} {C : Atlas Z} {F : X → Y} {G : Y → Z}
    {x : X} {f g : X → ℂ}
variable {U V W : Opens X} {S T : Set X}

namespace Ramification

namespace Square

open Metric

def sq (w : ℂ) : ℂ := w ^ 2

theorem onto : Function.Surjective sq :=
  fun z ↦ IsAlgClosed.exists_pow_nat_eq z (by decide : 0 < 2)

theorem analytic (p : ℂ) : AnalyticAt ℂ sq p := analyticAt_id.pow 2

theorem regular : line.Regular line sq := fun z ↦ line_iff.mpr (line_good.mpr (analytic z))

theorem proper : IsProperMap sq := by
  have h : IsProperMap (Polynomial.eval · (Polynomial.X ^ 2 : Polynomial ℂ)) :=
    Polynomial.isProperMap_eval _ (by simp)
  unfold sq
  simpa only [Polynomial.eval_pow,Polynomial.eval_X] using h

theorem points (w : ℂ) : sq ⁻¹' {sq w} = {w,-w} := by
  ext z
  exact sq_eq_sq_iff_eq_or_eq_neg

theorem point_zero : sq ⁻¹' {0} = {0} := by
  simpa [sq] using points 0

theorem point_count : (sq ⁻¹' {0}).ncard = 1 := by rw [point_zero,Set.ncard_singleton]

theorem finite (z : ℂ) : (sq ⁻¹' {z}).Finite := by
  obtain ⟨w,rfl⟩ := onto z
  rw [points]
  exact (Set.finite_singleton _).insert _

theorem sheets : Sheets sq {0}ᶜ 2 := by
  intro z hz
  refine ⟨finite _,?_⟩
  obtain ⟨w,rfl⟩ := onto z
  rw [points]
  apply Set.ncard_pair
  intro e
  have h : w = 0 := by
    have : 2 * w = 0 := by rw [two_mul,← eq_neg_iff_add_eq_zero]; exact e
    exact (mul_eq_zero.mp this).resolve_left two_ne_zero
  exact hz (by rw [h]; change sq 0 = 0; simp [sq])

theorem is_finite : FiniteMap (morphism regular) := (finite_morphism regular).mpr ⟨proper,finite⟩

theorem covered : IsCoveringMapOn sq {0}ᶜ :=
  isCoveringMapOn_npow 2 (by norm_num : ((2:ℕ) : ℂ) ≠ 0)

end Square

end Ramification

end Atlas

end ANNS.ChapterIII.ComplexGeometry
