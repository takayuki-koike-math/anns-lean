module

public import ANNS.ChapterIII.BumpGlobalApproximation
public import Oka.LerayModification

/-! # ANNS III.2.181. Holomorphic separation on the exterior and the hull bound -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Bumping.Runge

open Oka Oka.Transfer Oka.Stein Oka.Grauert
open Set Filter ComplexTangent
open scoped Topology
variable {X : Type} [TopologicalSpace X] {A : Functions X}
variable {U V W : Opens X} {f : C(U,ℂ)}
variable {x : X} {K L : Set X} {r : ℝ}
open ANNS.ChapterIII.Bumping.Support
open Oka.Grauert.Convexity
variable {D : Set X} {u v w : X → ℂ} {a : Atlas A}
open Metric
variable {F : ℕ → X → ℂ} {k : ℕ}
variable {P : ℕ → Opens X} {B : ℕ → Set X}
open ComplexGeometry.AnalyticGeometry.Contraction (sublevel)
open ComplexGeometry.AnalyticGeometry.Exhaustion (Exhausts closed_levels)
open Plurisubharmonic.Space
variable {v₀ : X → ℝ} {c b : ℝ}
open Oka.Grauert.Leray
variable {Y : Functions X}

theorem transfer_hol (m : SameFunctions A Y) (q : Hol A U u) : Hol Y U u := by
  obtain ⟨s,e⟩ := q
  obtain ⟨t,g⟩ := m.toRight U s
  exact ⟨t,fun y => (g y).trans (e y)⟩

theorem Approximates.transfer (m : SameFunctions A Y) (q : Approximates A U V) :
    Approximates Y U V := by
  refine ⟨q.le,?_⟩
  intro u h K k i D d j o g r hr
  obtain ⟨f,t,p,e⟩ := q.near (transfer_hol m.symm h) k i d j o g hr
  exact ⟨f,transfer_hol m t,p,e⟩

/-- A global function separating one exterior point from a compact and
    any finite collection of other points. -/
theorem Approximates.peak (q : Approximates A U ⊤) (k : IsCompact K) (i : K ⊆ U)
    (d : D.Finite) (j : x ∉ U) (m : x ∉ D) :
    ∃ s : A.Global, 1/4 < ‖A.val s x‖ ∧ ∀ y ∈ K ∪ D, ‖A.val s y‖ ≤ 1/4 := by
  let E := insert x (D \ (U : Set X))
  let t (y : X) : ℂ := if y = x then 1 else 0
  have z : Hol A U (fun _ => 0) := ⟨0,fun _ => map_zero _⟩
  have e : E.Finite := d.sdiff.insert x
  have a : Disjoint (U : Set X) E := by
    apply Set.disjoint_left.mpr
    rintro y hy (rfl | h)
    · exact j hy
    exact h.2 hy
  obtain ⟨v,p,f,g⟩ := q.near z (k.union (d.inter_of_left (U : Set X)).isCompact)
    (union_subset i inter_subset_right) e (subset_univ _) a t (by norm_num : (0 : ℝ) < 1/4)
  obtain ⟨s,rfl⟩ := p.global
  refine ⟨s,?_,?_⟩
  · have b : ‖A.val s x - 1‖ ≤ 1/4 := by simpa only [t,ite_true] using g x (mem_insert x _)
    have w := norm_sub_norm_le (1 : ℂ) (A.val s x)
    rw [norm_one,norm_sub_rev] at w
    linarith
  intro y hy
  by_cases h : y ∈ U
  · simpa only [sub_zero] using f y (hy.imp_right fun r => ⟨r,h⟩)
  have u := hy.resolve_left fun b => h (i b)
  have v : y ≠ x := by rintro rfl; contradiction
  simpa [t,v] using g y (mem_insert_of_mem _ (show y ∈ D \ (U : Set X) from ⟨u,h⟩))

theorem Approximates.hull (q : Approximates A U ⊤) (k : IsCompact K) (i : K ⊆ U) :
    A.hull K ⊆ U := by
  intro x hx
  by_contra j
  obtain ⟨s,p,e⟩ := q.peak k i finite_empty j (notMem_empty _)
  exact p.not_ge (hx s _ (fun y hy => e _ (Or.inl hy)))

theorem Approximates.separates (q : Approximates A U ⊤) (j : x ∉ U)
    {y : X} (m : x ≠ y) : ∃ s : A.Global, A.val s x ≠ A.val s y := by
  obtain ⟨s,p,e⟩ := q.peak isCompact_empty (empty_subset _) (finite_singleton y) j m
  exact ⟨s,fun h => p.not_ge (h.symm ▸ e y (Or.inr rfl))⟩

end ANNS.ChapterIII.Bumping.Runge
