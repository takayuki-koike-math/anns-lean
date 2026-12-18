module

public import Oka.ForsterFrame
public import Oka.ForsterLinearLimit

/-! The relation of equality of two locally lifted sections at a germ is sequentially closed. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Forster
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein AnalyticSpace ComplexStalk LocalRank
variable {X : AnalyticSpace} {M : SheafOfModules.{0} X.R} {n d : ℕ} {x : X}

namespace Frame
variable (F T : Frame M n)

theorem zero (h : x ∈ F.U) : F.value h 0 = 0 := by
  simpa using F.scaled h 0 (0 : F.Row)

theorem add (h : x ∈ F.U) (a b : F.Row) :
    F.value h (a + b) = F.value h a + F.value h b := by
  have e : F.matrix h (a + b) = F.matrix h a + F.matrix h b := by
    funext i
    exact map_add (F.P.atPoint ⟨x,h⟩) _ _
  rw [F.formula,e,map_add,F.formula,F.formula]

theorem approx (h : x ∈ F.U) {a : ℕ → F.Row} {b : F.Row} (ha : Tendsto a atTop (𝓝 b))
    (k : ℕ) (i : Fin n) :
    Cut.Approx (X.scalarAt x) (IsLocalRing.maximalIdeal (X.LocalRing x) ^ k)
      (fun r => F.matrix h b i - F.matrix h (a r) i) := by
  have hz : Tendsto (fun r => b i - a r i) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := b i)).sub (tendsto_pi_nhds.mp ha i)
  have hj := F.P.control ⟨x,h⟩ k hz
  simp only [map_sub] at hj
  exact hj

theorem limit (h : x ∈ F.U) (t : x ∈ T.U)
    {a : ℕ → F.Row} {b : F.Row} (ha : Tendsto a atTop (𝓝 b))
    {u : ℕ → T.Row} {v : T.Row} (hu : Tendsto u atTop (𝓝 v))
    (he : ∀ r, F.value h (a r) = T.value t (u r)) :
    F.value h b = T.value t v := by
  let _ := StalkModule.structureAt X.scalars M x
  simp only [F.formula,T.formula] at he ⊢
  exact linear_limit _ _ (F.approx h ha) (T.approx t hu) he

end Frame
end Oka.Grauert.Forster
