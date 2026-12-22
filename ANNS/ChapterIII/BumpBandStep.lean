module

public import ANNS.ChapterIII.BumpBand

/-! # ANNS III.2.181. Control of critical levels and stability under a bump -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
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
open ComplexGeometry.AnalyticGeometry 
open ComplexGeometry.AnalyticGeometry.Contraction (sublevel)
open ComplexGeometry.AnalyticGeometry.Exhaustion (Exhausts closed_levels)
variable {a b c t : ℝ}

/-- No regular level, no purity assumption. -/
theorem Band.prepared (h : Band P v a b) (d : Continuous v) (i : c ∈ Icc a b) :
    Prepared P (fun x => v x - c) (sublevel d c) ⊤ := by
  refine ⟨⟨fun j => PositiveOn.shift (h.good j) c,fun _ _ _ => sub_neg.symm⟩,
    fun _ => subset_univ _,?_⟩
  intro x hx
  have e : v x = c := frontier_lt_subset_eq d continuous_const hx
  exact h.cover x (e.symm ▸ i)

theorem Band.finite_data [T2Space X] [Finite ι] (h : Band P v a b)
    (l : Coordinates A) (d : Continuous v) (i : c ∈ Icc a b) :
    LocallyStein A (sublevel d c) ∧ ∃ V : Opens X, Bumped A (sublevel d c) V ∧
      closure (sublevel d c : Set X) ⊆ V := by
  let z := h.prepared d i
  refine ⟨z.locallyStein,?_⟩
  let _ := Fintype.ofFinite ι
  obtain ⟨u,V,r,_,k⟩ := ChainOf.construct l z.valid (D₀ := fun _ => True)
    (fun _ _ _ => Eventually.of_forall fun _ => trivial) trivial Finset.univ
  refine ⟨V,r.bumped,?_⟩
  intro x hx
  by_cases m : x ∈ sublevel d c
  · exact r.bumped.le m
  have f : x ∈ frontier (sublevel d c : Set X) := ⟨hx,fun j => m (interior_subset j)⟩
  obtain ⟨j,t⟩ := z.cover x f
  have y : v x = c := frontier_lt_subset_eq d continuous_const f
  apply (r.valid.desc j x ((P j).b.localized x t.ne')).mpr
  exact (k _ (Finset.mem_univ j) _ t).trans_eq (sub_eq_zero.mpr y)

/-- Every lowering remains valid on the *same* interval. The frontier of
    a new sublevel lies either on an old level or in a cutoff support. -/
theorem Band.step (h : Band P v a b) (j : ι)
    (g : ∀ k, (P k).Good (lower (P j) t v)) : Band P (lower (P j) t v) a b := by
  refine ⟨g,?_⟩
  intro x hx
  rcases ((P j).b.nonneg x).eq_or_lt with r|r
  · apply h.cover
    simpa only [lower,← r,mul_zero,sub_zero] using hx
  exact ⟨j,r⟩

theorem continuous_lower [T2Space X] (l : Coordinates A) (s : Site A) (t : ℝ)
    (d : Continuous v) : Continuous (lower s t v) :=
  d.sub (continuous_const.mul (s.b.continuous l))

theorem exhausts_lower [T2Space X] (s : Site A) (t : ℝ) (e : Exhausts v) :
    Exhausts (lower s t v) := by
  intro u
  apply ((e u).union s.b.compact).closure_of_subset
  intro x hx
  by_cases m : s.bump x = 0
  · exact Or.inl (subset_closure (show v x < u by
      simpa only [lower,m,mul_zero,sub_zero] using (show lower s t v x < u from hx)))
  exact Or.inr (s.b.subset (s.b.localized _ m))

end ANNS.ChapterIII.Bumping.Support

