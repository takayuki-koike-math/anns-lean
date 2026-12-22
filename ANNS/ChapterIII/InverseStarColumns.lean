module

public import ANNS.ChapterIII.MixedPairProduct

/-! # ANNS III.2.105. The inverse star and the degree signs in Appendix III.2.105 -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.Bidegree.FiberHodge

open Complex ComplexTangent ExteriorAlgebra OneOne
open scoped ComplexConjugate Classical ContDiff Topology TensorProduct ComplexOrder Matrix
open WithFrame WithFrame.Connection.Radial Set.powersetCard

variable {n p q k l r m : ℕ} {S T : Idx n} {v w u : Alg n} {i j : Fin (n+n)}

open TopologicalSpace Filter Set
open WithFrame.Connection

variable {U V : Opens (H n)} {x : H n} {a : H n → Mat n}
    {P Q : Mat n → Module.End ℂ (Alg n)}


variable (g : BaseMetric U)
local notation "S₁" => Natural.star.column g r
local notation "S₂" => Natural.unstar.column g r

theorem unstar_sign (u : Column U r) : S₂ u = signC g r (S₁ u) := by
  funext i
  apply evaluate_ext
  intro z hz
  simp only [signC,LinearMap.comp_apply,Natural.column_apply,Natural.local_apply _ _ _ hz]
  exact inverse_apply _ _

theorem sign_unstar (u : Column U r) : signC g r (S₂ u) = S₁ u := by
  have h : S₁ (S₂ u) = u := funext fun i ↦ operator_right g (u i)
  exact congrArg S₁ h

theorem hol_unstar {Γ : Square U r} (hΓ : Typed 1 0 Γ) (u : Column U r) :
    holOp Γ (S₂ u) = -(S₁ (S₁ (holOp Γ (S₁ u)))) := by
  rw [unstar_sign,hol_sign g hΓ]
  rfl

theorem anti_unstar (u : Column U r) :
    WithFrame.component U r .anti (S₂ u) =
      -(S₁ (S₁ (WithFrame.component U r .anti (S₁ u)))) := by
  rw [unstar_sign,anti_sign]
  rfl

end ANNS.ChapterIII.Bidegree.FiberHodge
