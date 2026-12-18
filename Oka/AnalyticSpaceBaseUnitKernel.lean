module

public import Oka.AnalyticSpaceBaseLinear

/-! The kernel of the adjunction unit along a quotient is the submodule of multiples of its ideal. This works for nonreduced strata and arbitrary coefficients. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan BaseSquare TraceChange ComplexStalk StalkModule


namespace BaseChange
variable {W X Y Z : AnalyticSpace}
variable (k : Z ⟶ Y) (z : Z) {P : SheafOfModules.{0} Y.R} {Q : SheafOfModules.{0} Z.R}

variable (P)
theorem unit_kernel (e : Function.Surjective (k.stalkMap z)) (x : G Y.scalars P (k.base z)) :
    let _ := ring Y.T (k.base z)
    let _ := structureAt Y.scalars P (k.base z)
    unitLinear k z P x = 0 ↔ x ∈ RingHom.ker (k.stalkMap z) •
      (⊤ : Submodule (Y.LocalRing (k.base z)) (G Y.scalars P (k.base z))) := by
  let _ := ring Y.T (k.base z)
  let _ := ring Z.T z
  let _ := structureAt Y.scalars P (k.base z)
  let _ := structureAt Z.scalars ((pull k).obj P) z
  let φ := k.stalkMap z
  let v := Ringed.stalkMap k.lift.σ Y.scalars Z.scalars z (Ringed.unit k.lift.σ P)
  have t : ChangeScalars.QuotientTest φ (RingHom.ker φ) ⊥ := by
    constructor
    · intro y
      obtain ⟨r,rfl⟩ := e y
      exact ⟨r,by change k.stalkMap z r - k.stalkMap z r = 0; rw [sub_self]⟩
    exact fun _ h => RingHom.mem_ker.mpr h
  change v x = 0 ↔ _
  constructor
  · intro a
    exact ChangeScalars.tensor_reflect v t
      (Ringed.unit_tensor k.lift.σ Y.scalars Z.scalars z P Z.T Y.T) x (by rw [a]; exact zero_mem _)
  intro a
  have b := ChangeScalars.smul_map v (RingHom.ker φ) ⊥ x a (fun _ l => RingHom.mem_ker.mp l)
  rwa [Submodule.bot_smul,Submodule.mem_bot] at b

theorem unit_point (k : pt ⟶ Y) (p : pt) (x : G Y.scalars P (k.base p)) :
    unitLinear k p P x = 0 ↔ x ∈ IdealFamily.part Y.scalars
      (TraceFormal.pointIdeal Y.T (k.base p)) P (k.base p) := by
  let _ := ring Y.T (k.base p)
  let _ := structureAt Y.scalars P (k.base p)
  have a := unit_kernel k p P ((pt_closed k).onto p) x
  dsimp only at a
  rw [pt_kernel] at a
  refine a.trans ?_
  unfold IdealFamily.part TraceFormal.pointIdeal
  rw [IdealFamily.along_point]
end BaseChange
end Oka.Grauert.AnalyticSpace
