module

public import Oka.ForsterJetMap

/-! Passing from attainable first jets on ambient domains to actual first jets of global sections. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Forster
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein AnalyticSpace ComplexStalk LocalRank
variable {X : AnalyticSpace} {M : SheafOfModules.{0} X.R} {n d : ℕ} {x : X}

theorem span_after {I E W Z : Type} [Fintype I]
    [AddCommGroup E] [Module ℂ E] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup Z] [Module ℂ Z]
    (f : E →ₗ[ℂ] W) (g : E →ₗ[ℂ] Z) (h : ∀ v, f v = 0 → g v = 0)
    (s : I → E) (t : E) (u : f t ∈ Submodule.span ℂ (Set.range (f ∘ s))) :
    g t ∈ Submodule.span ℂ (Set.range (g ∘ s)) := by
  rw [← Fintype.range_linearCombination] at u ⊢
  obtain ⟨a,ha⟩ := u
  have k := h ((∑ i, a i • s i) - t)
  simp only [Fintype.linearCombination_apply,Function.comp_apply] at ha
  have e := k (by rw [map_sub,map_sum]; simp only [map_smul,ha,sub_self])
  rw [map_sub,map_sum,sub_eq_zero] at e
  exact ⟨a,by simpa only [Fintype.linearCombination_apply,Function.comp_apply,map_smul] using e⟩

theorem Frame.jet_span {J : Type} [Fintype J] (F : Forster.Frame M n) (h : x ∈ F.U)
    (a : J → F.Row) (b : F.Row)
    (e : F.jetMap (F.center h) b ∈
      Submodule.span ℂ (Set.range fun k => F.jetMap (F.center h) (a k))) :
    First.mk M x (F.value h b) ∈ Submodule.span ℂ
      (Set.range fun k => First.mk M x (F.value h (a k))) :=
  span_after (F.jetMap (F.center h)) ((First.mk M x).comp (F.linear h))
    (fun _ k => (Submodule.Quotient.mk_eq_zero (First.kernel M x)).mpr (F.jet_kernel h _ k))
    a b e
end Oka.Grauert.Forster
