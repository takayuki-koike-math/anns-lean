module

public import Oka.PrincipalPartsComparison
public import Oka.PrincipalPartsUniform
public import Oka.AnalyticSpaceBaseFibre

/-! An arbitrary holomorphic base change preserves the entire relative Hilbert--Samuel function, including nonreduced fibres. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.PrincipalParts
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 95000
open Transfer Stein AnalyticSheaf AnalyticSpace StalkRing ComplexStalk RegularSequence BaseChange FibreDimension
variable {W X Y Z : AnalyticSpace} {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {i : Z ⟶ Y}
variable {M : SheafOfModules.{0} X.R} {w : W} {n k : ℕ}
variable (u : IsPullback j g f i) (m : Coherent X.R M)
include u m

theorem relative_cartesian (w : W) :
    relativeLength g ((pull j).obj M) w = relativeLength f M (j.base w) := by
  let F := closedFibre g (g.base w)
  let z := onFibre g (g.base w) w rfl
  have t := BaseChange.section_pullback u (g.base w)
  have e : i.base (g.base w) = f.base (j.base w) := (base_apply u.w w).symm
  rw [e] at t
  funext n
  rw [← relative_eq f m,parts_length (z := z) t rfl m]
  exact length_pull (F.inclusion ≫ j) rfl M z n

theorem relative_pull (P : (ℕ → ℕ) → Prop) :
    {w | P (relativeLength g ((pull j).obj M) w)} =
      j.base ⁻¹' {x | P (relativeLength f M x)} :=
  Set.ext fun w => by rw [Set.mem_preimage,mem_ofPred_eq,mem_ofPred_eq,relative_cartesian u m]

theorem short_pull (w : W) (n : ℕ) :
    FibreShort g ((pull j).obj M) w n ↔ FibreShort f M (j.base w) n := by
  rw [fibre_short_iff g (coherent_pull j m),fibre_short_iff f m,relative_cartesian u m]
end Oka.Grauert.AnalyticSpace.PrincipalParts
