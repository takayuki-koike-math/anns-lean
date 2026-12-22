module

public import ANNS.ChapterIII.SteinPotentialLimit

/-! # ANNS III.2.157 and III.2.188. Stein spaces are strongly 1-complete -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1380000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Exhaustion

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Set
open Coherence
variable {R T : LocRingSpC} {x : R.space} {K : Set R.space}
open Plurisubharmonic Plurisubharmonic.Space Potentials
open scoped Topology ContDiff
variable {U V : Opens R.space} {Z : Set R.space} {D : Set T.space}
variable (h : IsComplexSpace R) (k : IsComplexSpace T) {f : R ⟶ T}
open ComplexTangent
variable {n : ℕ}
open Contraction

/-- The forward implication after Definition III.2.157 for arbitrary complex
    spaces. Global holomorphic convexity and point separation are taken on
    the given ringed space, without assuming any embedding or dimension bound. -/
theorem complete_of_stein (s : SteinSpace R) : StronglyOneComplete h := by
  let := h.hausdorff
  let := h.countable
  let := remark_2_30 h
  obtain ⟨v,e,a⟩ := stein_exhaustion (s.oka h)
  exact ⟨v,fun x _ => (a x).smooth,e,fun x _ => (a x).strict⟩

/-- The form of (223) for the exhaustion constructed in III.2.185 from
    any contraction as in III.2.183. -/
theorem rossi_of_contraction (r : Reduced R) (p : IsContraction f) :
    RossiBasis h (exceptional f) :=
  contracted_basis h r p (complete_of_stein p.complex p.stein)

/-- Intrinsic version with the union of all compact irreducible positive
    dimensional analytic subsets, without naming a contraction. -/
theorem rossi_intrinsic (m : IsComplexManifold R) (d : FiniteDegree R 1) :
    RossiBasis h (compactLocus R) := by
  obtain ⟨T,f,p⟩ := contract m d
  rw [p.locus h]
  exact rossi_of_contraction h (Components.manifold_reduced m) p

theorem strong_of_first (m : IsComplexManifold R) (d : FiniteDegree R 1) :
    StronglyOneConvex h := by
  obtain ⟨T,f,p⟩ := contract m d
  obtain ⟨v,a,_⟩ := rossi_of_contraction h (Components.manifold_reduced m) p
  exact a.convex p.compact

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Exhaustion
