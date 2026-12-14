module

public import ANNS.ChapterI.ExteriorAction

/-! # Moving a scalar exterior factor across a pairing of dual bundles

The sum-indexed evaluations use the ordinary frames on p+k+q and k+(p+q),
with exactly the order-preserving casts. Only the interchange of p and k
contributes a sign.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.ExteriorAction
open ExteriorPairing

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    {p q k : ℕ}
open ExteriorProduct

theorem cast_first {l m : ℕ} (h : l=m) (b : E [⋀^Fin l]→ₗ[ℝ] F)
    (c : E [⋀^Fin q]→ₗ[ℝ] (F →L[ℂ] ℂ)) (v : Fin (m+q) → E) :
    wedgeFinLM evaluationPairing (b.domDomCongr (finCongr h)) c v =
      wedgeFinLM evaluationPairing b c (v ∘ finCongr (congrArg (· + q) h)) := by
  subst m
  rfl

theorem move_scalar [IsAddTorsionFree F] (a : Form E ℂ (Fin p)) (b : Form E F (Fin k))
    (c : Form E (F →L[ℂ] ℂ) (Fin q)) (v : Fin (p+k+q) → E) :
    wedgeAlgebraic (act a b) c (v ∘ finSumFinEquiv) =
      (-1 : ℂ)^(p*k) * wedgeAlgebraic b (act a c)
        (v ∘ finCongr (show k+(p+q)=p+k+q by omega) ∘ finSumFinEquiv) := by
  have h := wedgeFin_assoc (scalarAction (F := F)).flip evaluationPairing
    scalarAction evaluationPairing (fun x z l ↦ l.map_smul z x)
    b.toAlternatingMap a.toAlternatingMap c.toAlternatingMap
  change wedgeFinLM evaluationPairing
    (wedgeFinLM scalarAction a.toAlternatingMap b.toAlternatingMap) c.toAlternatingMap v=
    (-1 : ℂ)^(p*k) * wedgeFinLM evaluationPairing b.toAlternatingMap
      (wedgeFinLM scalarAction a.toAlternatingMap c.toAlternatingMap)
      (v ∘ finCongr (show k+(p+q)=p+k+q by omega))
  rw [wedgeFin_flip scalarAction,map_zsmul,LinearMap.smul_apply,smul_apply,cast_first,h,
    AlternatingMap.domDomCongr_apply,zsmul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one]
  rfl

end ANNS.ExteriorAction
