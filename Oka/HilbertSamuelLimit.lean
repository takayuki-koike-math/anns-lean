module

public import Oka.HilbertSamuelDiagram

/-! Every sequence of lower diagrams has a limit along an ultrafilter which dominates the diagrams and realizes each fixed truncation eventually. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.HilbertSamuel
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 240000
variable {d r n k : ℕ}

variable {ι : Type} (U : Ultrafilter ι) (D : ι → Set (Term d r))

theorem limit_down (h : ∀ i, Down (D i)) : Down (limitSet U D) := by
  intro j a b l t
  exact Eventually.mono t (fun i e => h i j l e)

theorem limit_dominates (h : ∀ i, Down (D i)) :
    ∀ᶠ i in (U : Filter ι), D i ⊆ limitSet U D := by
  have e : ∀ᶠ i in (U : Filter ι), ∀ j : Fin r, ∀ a : Fin d → ℕ,
      (j,a) ∈ D i → (j,a) ∈ limitSet U D :=
    eventually_all.mpr fun j =>
      limit_contains U (fun i => {a | (j,a) ∈ D i}) (fun i => h i j)
  exact e.mono (fun _ v t => v t.1 t.2)

theorem limit_truncation (h : ∀ i, Down (D i)) (n : ℕ) :
    ∀ᶠ i in (U : Filter ι), count (D i) n = count (limitSet U D) n := by
  have e : ∀ᶠ i in (U : Filter ι), ∀ t ∈ terms (limitSet U D) n, t ∈ D i :=
    (terms_finite _ _).eventually_all.mpr fun _ t => t.1
  filter_upwards [limit_dominates U D h,e] with i l a
  have f : terms (D i) n = terms (limitSet U D) n :=
    Set.Subset.antisymm (inter_subset_inter l (Set.Subset.refl _))
      (fun t m => ⟨a t m,m.2⟩)
  exact congrArg Set.ncard f
end Oka.Grauert.HilbertSamuel
