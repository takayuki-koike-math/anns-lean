module

public import ANNS.ChapterIII.BumpEnlarge

/-! # ANNS III.2.158. The finite chain of compactly contained enlargements -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Bumping.Support

open Set Filter ComplexTangent Plurisubharmonic
open scoped Topology ContDiff
open ANNS.Convexity Jet Strict
variable {n : ℕ} {x y z : H n} {f g : H n → ℝ} {D : Set (H n)}
open Oka.Stein Oka.Grauert Oka.Transfer
open ComplexGeometry Plurisubharmonic.Space Metric
variable {X : Type} [TopologicalSpace X] {A : Functions X} {U W : Opens X}
variable {v : X → ℝ} {p : X}
variable {V Q : Opens X} {w : X → ℝ} {ι : Type} {P : ι → Site A}
variable {D₀ : (X → ℝ) → Prop}

/-- Additional conditions on defining functions, e.g. nonvanishing of
    the differential on all the closed coordinate balls. -/
def StableUnder (P : ι → Site A) (D₀ : (X → ℝ) → Prop) : Prop :=
  ∀ u, D₀ u → ∀ j, ∀ᶠ t in 𝓝 (0 : ℝ), D₀ (lower (P j) t u)

/-- The actual finite list of enlargements, retaining the defining function
    after each operation, its inequalities on all the balls and the index
    of the ball used at each step. -/
inductive ChainOf (P : ι → Site A) (D₀ : (X → ℝ) → Prop) (U : Opens X) :
    (X → ℝ) → Opens X → Prop where
  | start {v : X → ℝ} : Valid P v U → D₀ v → ChainOf P D₀ U v U
  | step {v : X → ℝ} {V : Opens X} (a : ChainOf P D₀ U v V) (j : ι) (t : ℝ) (ht : 0 < t)
      (g : ∀ i, (P i).Good (lower (P j) t v)) (e : D₀ (lower (P j) t v)) :
      ChainOf P D₀ U (lower (P j) t v) ((P j).enlarge V (g j))

namespace ChainOf

theorem valid (h : ChainOf P D₀ U v V) : Valid P v V := by
  induction h with
  | start h _ => exact h
  | step _ j _ ht g _ ih => exact ih.enlarge j ht.le g

theorem extra (h : ChainOf P D₀ U v V) : D₀ v := by
  cases h with
  | start _ h => exact h
  | step _ _ _ _ _ e => exact e

theorem bumped (h : ChainOf P D₀ U v V) : Bumped A U V := by
  induction h with
  | start => exact .refl _
  | @step u Q a j t ht g e ih =>
    have l := a.valid
    have m := l.enlarge j ht.le g
    exact ih.trans (.step ((P j).formula Q (g j))
      ((P j).stein (g j) (m.desc j)) ((P j).stein (l.good j) (l.desc j)))

theorem bounded [T2Space X] (h : ChainOf P D₀ U v V)
    (k : IsCompact (closure (U : Set X))) (i : closure (U : Set X) ⊆ W)
    (b : ∀ j, (P j).outer ⊆ W) :
    IsCompact (closure (V : Set X)) ∧ closure (V : Set X) ⊆ W := by
  induction h with
  | start => exact ⟨k,i⟩
  | @step u Q a j t ht g e ih =>
    have c := ih.1.union (P j).b.compact
    have l : (((P j).enlarge Q (g j)) : Set X) ⊆ closure (Q : Set X) ∪ (P j).outer := by
      intro x hx
      rcases Site.mem_enlarge.mp hx with r|r
      · exact Or.inl (subset_closure r)
      exact Or.inr ((P j).b.subset r.1)
    exact ⟨c.closure_of_subset l,(closure_minimal l c.isClosed).trans (union_subset ih.2 (b j))⟩

theorem construct [Finite ι] [T2Space X] (d : Coordinates A) (l : Valid P v U)
    (a : StableUnder P D₀) (e : D₀ v) (s : Finset ι) :
    ∃ (w : X → ℝ) (V : Opens X), ChainOf P D₀ U w V ∧ w ≤ v ∧
      ∀ i ∈ s, ∀ x, 0 < (P i).bump x → w x < v x := by
  induction s using Finset.induction_on with
  | empty => exact ⟨v,U,.start l e,le_rfl,by simp⟩
  | @insert j s _ ih =>
    obtain ⟨u,Q,h,b,c⟩ := ih
    have r : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, (P i).Good (lower (P j) t u) :=
      eventually_all.mpr fun i => (P i).perturb (h.valid.good i)
        (P j).bump ((P j).b.smooth_two d)
    obtain ⟨t,ht,g,y⟩ := (Eventually.and
      (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t)
      ((r.and (a _ h.extra j)).filter_mono nhdsWithin_le_nhds)).exists
    have z := lower_le (P j) ht.le u
    refine ⟨_,_,.step h j t ht g y,z.trans b,?_⟩
    intro i hi x hx
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact (sub_lt_self (u x) (mul_pos ht hx)).trans_le (b x)
    exact lt_of_le_of_lt (z x) (c _ hi x hx)

end ChainOf

end ANNS.ChapterIII.Bumping.Support

