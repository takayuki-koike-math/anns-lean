module

public import ANNS.ChapterIII.BumpExpansion

/-! # ANNS III.2.158–159. Smooth domains and restriction maps at every step -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1820000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Bump

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Set
open Coherence
variable {R T : LocRingSpC} {x : R.space} {K : Set R.space}
open Oka.Stein Oka.Grauert.AnalyticSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterIII.SectionTopology ANNS.ChapterIII.Bumping
open CartanSerre
variable {U V W : Opens R.space}
variable {M : SheafOfModules.{0} (structureSheaf R)}
variable (h : IsComplexSpace R) (m : Coherent M)
open ANNS.ChapterIII.Bumping.Support Filter
open scoped Topology ContDiff
variable (a : IsComplexManifold R)
open Plurisubharmonic
open Oka.Grauert
variable {L : Opens R.space}

variable {a}

/-- Enlargement by coordinate balls localized in an arbitrary open
    neighbourhood of the boundary. This can be applied inside a tube. -/
theorem expand_of_definer {v : R.space → ℝ} (b : StrictDefiner (functions a) v U)
    (k : IsCompact (closure (U : Set R.space))) (i : closure (U : Set R.space) ⊆ W)
    (u : frontier (U : Set R.space) ⊆ L) :
    ∃ (N : ℕ) (Ω B : ℕ → Opens R.space), Expansion a U L W N Ω B := by
  let _ := a.hausdorff
  have d : Coordinates (functions a) := coordinates a
  obtain ⟨J,t,P,l,g⟩ := b.prepare d k (W := W ⊓ L)
    (fun _ hx => ⟨i (frontier_subset_closure hx),u hx⟩)
  obtain ⟨w,V,r,c⟩ := l.chain d b.defines (controlled_stable d P) g
  obtain ⟨N,Ω,B,e⟩ := r.stages
  have cover (x) (hx : x ∈ frontier (U : Set R.space)) : ∃ j, x ∈ (P j).dom := by
    obtain ⟨j,y⟩ := l.cover x hx
    exact ⟨j,(P j).b.le_of_pos y⟩
  refine ⟨N,Ω,B,e.first,by rw [e.last]; exact c,e.covered c,?_,?_,?_,?_,
    fun j h => (e.step j h).2.1,fun j h => (e.step j h).2.2⟩
  · intro j hj
    obtain ⟨z,p⟩ := e.stage j hj
    exact strongly_of_definer (p.strict_definer cover)
  · intro j hj
    obtain ⟨z,p⟩ := e.stage j hj
    exact p.bounded k i (fun j _ hy => (l.small j hy).1)
  · intro h j hj
    obtain ⟨z,p⟩ := e.stage j hj
    exact p.connected h
  intro j hj
  obtain ⟨n,y⟩ := (e.step j hj).1
  rw [y]
  have s := (P n).b.compact
  exact ⟨⟨(P n).b,rfl⟩,s.closure_of_subset (P n).b.subset,
    fun _ hx => (l.small n (closure_minimal (P n).b.subset s.isClosed hx)).2⟩

theorem StronglyPseudoconvex.expand (b : StronglyPseudoconvex a U)
    (k : IsCompact (closure (U : Set R.space))) (i : closure (U : Set R.space) ⊆ W)
    (u : frontier (U : Set R.space) ⊆ L) :
    ∃ (N : ℕ) (Ω B : ℕ → Opens R.space), Expansion a U L W N Ω B := by
  obtain ⟨v,s⟩ := b.defining_function k
  exact expand_of_definer s k i u

namespace Expansion
variable {N : ℕ} {Ω B : ℕ → Opens R.space} (e : Expansion a U L W N Ω B)

include e m

theorem restriction_step (j : ℕ) (hj : j < N) (q : ℕ) :
    let f := restriction (example_2_31_i a) M (e.step j hj).le q
    (0 < q → Function.Surjective f) ∧ (1 < q → Function.Bijective f) :=
  ⟨surjective _ m (e.step j hj),bijective _ m (e.step j hj)⟩

theorem restriction_final (q : ℕ) :
    let f := restriction (example_2_31_i a) M e.all.le q
    (0 < q → Function.Surjective f) ∧ (1 < q → Function.Bijective f) :=
  ⟨surjective _ m e.all,bijective _ m e.all⟩

end Expansion

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Bump
