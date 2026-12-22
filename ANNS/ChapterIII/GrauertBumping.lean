module

public import ANNS.ChapterIII.BumpDomains
public import ANNS.ChapterIII.CollarTheorem

/-! # ANNS III.2.158. Grauert bumping inside a smooth tube -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1540000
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

/-- Grauert's bumping lemma. The family of coordinate balls lives
    inside the product neighbourhood parametrized by the same
    defining function, with compact closure inside the prescribed W. -/
theorem StronglyPseudoconvex.bumping (b : StronglyPseudoconvex a U)
    (k : IsCompact (closure (U : Set R.space))) (n : (frontier (U : Set R.space)).Nonempty)
    (i : closure (U : Set R.space) ⊆ W) :
    ∃ v : R.space → ℝ, StrictDefiner (functions a) v U ∧
      ∃ (T : Collar.Tube (functions a) v U W) (N : ℕ) (Ω B : ℕ → Opens R.space),
        Expansion a U T.L W N Ω B ∧ 0 < N := by
  let _ := a.hausdorff
  obtain ⟨v,g⟩ := b.defining_function k
  have c := k.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨T⟩ := Collar.tubular (coordinates a) g c n (frontier_subset_closure.trans i)
  obtain ⟨N,Ω,B,e⟩ := expand_of_definer g k i T.mem
  obtain ⟨x,hx⟩ := n
  obtain ⟨j,r,_⟩ := e.cover _ hx
  exact ⟨v,g,T,N,Ω,B,e,(Nat.zero_le _).trans_lt r⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Bump
