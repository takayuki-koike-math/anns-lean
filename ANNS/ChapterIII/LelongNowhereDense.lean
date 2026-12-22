module

public import ANNS.ChapterIII.GlobalDdcNumber

/-! # ANNS III.2.102. Strictly positive upper levels are closed and nowhere dense before invoking the analytic-set theorem -/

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

open Plurisubharmonic Plurisubharmonic.LelongNumber
open Plurisubharmonic.PotentialCurrent (ClosedPositive)
open AnalyticGeometry.Integration.Lelong (CoeffCurrent)

variable {A : Atlas X} {B : Atlas Y} {C : Atlas Z} {F : X → Y} {G : Y → Z}
    {U V W : Opens X} {a b : Chart X} {x : X}
    {u v w : X → WithBot ℝ} {r s : X → ℝ}

namespace Potential

variable {c : ℝ}

theorem Data.level_pole (h : A.Pure n) (hn : 0 < n)
    (P : Data A) (p : X) (hx : x ∈ P.domain p)
    (hc : 0 < c) (he : x ∈ level P.toGlobal c) : P.function p x = ⊥ := by
  apply lelong_pole h hn (P.valid p) hx
  have ht : 0 < currentNumber P.toGlobal x := hc.trans_le he
  rw [P.lelong_eq p hx] at ht
  exact pos_of_mul_pos_right ht (by positivity)

theorem level_interior (h : A.Pure n) (hn : 0 < n) (T : Global A) (hc : 0 < c) :
    interior (level T c) = ∅ := by
  obtain ⟨P,rfl⟩ : ∃ P : Data A,P.toGlobal = T := Quotient.exists_rep T
  apply eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨y,⟨hy,hy'⟩,he⟩ := _root_.mem_closure_iff.mp ((P.valid x).dense (P.center x)) _
    ((P.domain x).isOpen.inter isOpen_interior) ⟨P.center x,hx⟩
  exact he (P.level_pole h hn x hy hc (interior_subset hy'))

theorem level_nowhere_dense (h : A.Pure n) (hn : 0 < n)
    (T : Global A) (hc : 0 < c) : IsNowhereDense (level T c) := by
  rw [IsNowhereDense,(level_closed h hn T c).closure_eq,level_interior h hn T hc]

theorem level_mono (T : Global A) : Antitone (level T) :=
  fun _ _ h _ hx ↦ h.trans hx

end Potential

end Atlas
end ANNS.ChapterIII.ComplexGeometry
