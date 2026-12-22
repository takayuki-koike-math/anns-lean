module

public import ANNSUedaBridge.FormalIVLimitRow

/-! # ANNS IV.2.16. Exactness at the middle of the limit sequence, on every open -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Filter Topology
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open ANNS.ChapterIV.JetTopology
open FormalPrinciple.Change

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option Elab.async false

open Intrinsic JetStage
open FormalSpace.Completed ModuleTower Cartier.Pullback
open CategoryTheory.Limits
namespace FormalModules
variable {R : LocRingSpC} {M N P : Sh R} {x : R.space} {U V W : Opens R.space}
variable {n m : ℕ} {I J : Type} [Fintype I] [Fintype J]

namespace Vanishing

open Sequence

variable (T : StageSystem R)

theorem factor_limit {s : Coherence.Sec (limit (clouds T)) U}
    (e : (releaseLim T).val.app (op U) s = 0) :
    ∃ t : Coherence.Sec (limit T) U, (enterLim T).val.app (op U) t = s := by
  have b (n : ℕ) : (residue (term T n)).val.app (op U) (read (clouds T) n s) = 0 := by
    rw [← read_release,e]
    rw [Sequence.read,map_zero]
  choose a z using fun n => factor (b n)
  have w {i j : ℕ} (d : i ≤ j) : (down T d).val.app (op U) (a j) = a i := by
    apply enter_injective (term T i) U
    rw [germs_apply,z,z]
    exact read_down (clouds T) d s
  obtain ⟨t,y,_⟩ := limit_sections T U a w
  refine ⟨t,read_ext (clouds T) ?_⟩
  intro n
  rw [read_enter,y,z]

theorem limitRow_exact : (limitRow T).Exact := by
  apply (Oka.Transfer.exact_iff _).mpr
  intro A t e y b
  obtain ⟨s,v⟩ := factor_limit T (U := A) (s := t) e
  exact ⟨A,le_rfl,b,s,v.trans (Oka.Transfer.rst_id _ t).symm⟩

end Vanishing

end FormalModules

end ANNS.ChapterIV.SteinLimit
