module

public import Oka.ForsterResidueQuotient

/-! Lifting a prescribed generating tuple modulo a coherent ideal while retaining the given tuple on the entire thickened subspace. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Forster
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein AnalyticSpace ComplexStalk LocalRank AnalyticDimension AnalyticSets
variable {X : AnalyticSpace} {M N L : SheafOfModules.{0} X.R} {n d k j : ℕ} {x : X}
variable {E F K Z : Set X} {I J : Type} [Fintype I] [Fintype J]
variable {U : Set X}

theorem spans_of_injective (m : Coherent X.R M) (n : Coherent X.R N) (f : M ⟶ N)
    {s : I → Sec M ⊤} {t : I → Sec N ⊤} (h : SpansAt t x)
    (i : Function.Injective (fibreMap f x)) (e : ∀ j, action f ⊤ (s j) = t j) :
    SpansAt s x := by
  rw [spans_iff_fibre m]
  apply Submodule.map_injective_of_injective i
  have l : (fibreMap f x) ∘ (fun j => fibreValue (s j) x) = fun j => fibreValue (t j) x := by
    funext j
    rw [Function.comp_apply,← fibreValue_action,e]
  rw [Submodule.map_span,← Set.range_comp,l,(spans_iff_fibre n _ _).mp h]
  exact top_unique (by rw [← (spans_iff_fibre n _ _).mp h,← l,Set.range_comp,
    ← Submodule.map_span]; exact Submodule.map_mono le_top) |>.symm

theorem lift_prescribed (P : ClosedIdeal X) (H : IsStein X.A) (m : Coherent X.R M)
    (a : EstimateOn M P.locusᶜ k)
    (v : Fin k → Sec (modIdeal P M) ⊤) (h : Thickening.Generates _ v) :
    ∃ t : Fin k → Sec M ⊤, Thickening.Generates M t ∧
      ∀ j, action (reduce P M) ⊤ (t j) = v j := by
  choose t e using fun j => lift_sections H (reduce P M) m (mod_coherent P m) (v j)
  have w (x : X) (hx : x ∉ P.locusᶜ) : SpansAt t x :=
    spans_of_injective m (mod_coherent P m) _ ((spans_iff v).mp h x)
      (reduce_bijective P m (not_not.mp hx)).1 e
  obtain ⟨s,g⟩ := relative_generators H m (sub_coherent P m) (embed P M) a (off_open P)
    (off_onto P m) (fun x hx => on_zero P _ _ (not_not.mp hx)) t w
  refine ⟨_,g,fun j => ?_⟩
  rw [map_add,e,action_null (show embed P M ≫ reduce P M = 0 from cokernel.condition _),add_zero]
end Oka.Grauert.Forster
