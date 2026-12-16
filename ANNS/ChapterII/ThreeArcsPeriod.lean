module

public import ANNS.ChapterII.ThreeArcsGood
public import ANNS.ChapterI.CellCircle

/-! # ANNS Exercise II.3(iii), Appendix pp.888–889. The sum of the three oriented edges is evaluation on the positive generator. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.ThreeArcs

open ANNS.AlgebraicTopology Topology TopologicalComparison Comparison
attribute [local instance] has_ext
open DegreeOne unitInterval
variable {G : Type} [AddCommGroup G]

def quarter : I := ⟨1/4,by constructor <;> norm_num⟩
def half : I := ⟨1/2,by constructor <;> norm_num⟩

def time : ℕ → I
  | 0 => 0
  | 1 => quarter
  | 2 => half
  | _ => 1

def chart : ℕ → Fin 3
  | 0 => 0
  | 1 => 1
  | _ => 2

theorem increasing (k : ℕ) (h : k ≤ 2) : time k ≤ time (k+1) := by
  change (time k).val ≤ (time (k+1)).val
  interval_cases k <;> norm_num [time,half,quarter]

theorem subordinate (k : ℕ) (h : k ≤ 2) :
    Set.MapsTo (integerLoop 1) (Set.Icc (time k) (time (k+1))) (V (chart k)) := by
  intro u hu
  have h₁ : (time k).val ≤ u.val := hu.1
  have h₂ : u.val ≤ (time (k+1)).val := hu.2
  change Cell.once u ∈ V (chart k)
  rw [Cell.once_apply]
  interval_cases k <;> norm_num [time,quarter,half] at h₁ h₂ <;>
    exact ⟨u.val,⟨by linarith,by linarith⟩,rfl⟩

abbrev Edges (G : Type) [AddCommGroup G] := A (GX X G) V 1

def totalValue (a : Edges G) :=
  entry a 0 1 (circleCover (1 / 4)) + entry a 1 2 (circleCover (1 / 2)) + entry a 2 0 1

def period (G : Type) [AddCommGroup G] : Hc (GX X G) V 1 →+ G :=
  (loopValue (X := X) (integerLoop 1) G).toAddMonoidHom.comp (singular G 1).toAddMonoidHom

theorem period_cl (a : Edges G) (ha : d (GX X G) V 1 a = 0) :
    period G (cl a ha) = totalValue a := by
  have h := loop_sum (X := X) (integerLoop 1) a ha total 2 time chart rfl rfl increasing subordinate
  rw [SingularEdge.toSingular_good total good] at h
  refine h.trans ?_
  rw [Finset.sum_range_succ,Finset.sum_range_one]
  change entry a 0 1 (Cell.once quarter) + entry a 1 2 (Cell.once half) + entry a 2 0 1 = _
  rw [Cell.once_apply,Cell.once_apply]
  rfl

end ANNS.ChapterII.OrderedCech.ThreeArcs
