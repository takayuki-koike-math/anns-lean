module

public import Oka.ForsterPrune

/-! Exactly the residue dimension many global sections suffice to generate at a chosen point of a Stein space. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Forster
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein AnalyticSpace ComplexStalk LocalRank
variable {X : AnalyticSpace} {M : SheafOfModules.{0} X.R} {n d : ℕ} {x : X}

theorem at_point (H : IsStein X.A) (m : Coherent X.R M) (x : X)
    (u : number M x ≤ n) :
    ∃ s : Fin n → Sec M ⊤, generates X.scalars M x (fun i => atGerm (s i) x) := by
  obtain ⟨I,t,g,U,k,l⟩ := X.T.compact_theoremA H m (isCompact_singleton (x := x))
  have hu : x ∈ U := k rfl
  have he := germs_generate X.scalars l hu
  have r : germs X.scalars (fun j => rst M le_top (g j)) hu =
      (fun j => atGerm (g j) x) := funext fun j => ComplexStalk.at_res X.scalars _ _ _
  rw [r] at he
  let f := fun s : Sec M ⊤ => LocalRank.project X.T X.scalars M x (atGerm s x)
  have eq : Submodule.span ℂ (Set.range (f ∘ g)) = ⊤ := by
    rw [← Fintype.range_linearCombination,LinearMap.range_eq_top]
    exact columns_surjective X.T X.scalars M x X.atlas (constants X) _ he
  obtain ⟨s,hs⟩ := prune f g eq u
  rw [← Fintype.range_linearCombination,LinearMap.range_eq_top] at hs
  exact ⟨s,generate_of_columns X.T X.scalars M x X.atlas _ m.1 hs⟩

theorem lower_bound (s : Fin n → Sec M ⊤) (g : Thickening.Generates M s) :
    BoundedBy M n := by
  intro x
  simpa only [Fintype.card_fin] using
    LocalRank.lower X.T X.scalars M x X.atlas (constants X) g trivial
end Oka.Grauert.Forster
