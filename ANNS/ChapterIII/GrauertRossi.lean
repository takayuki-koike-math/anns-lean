module

public import ANNS.ChapterIII.GrauertRungeLevels

/-! # ANNS III.2.188. Rossi injectivity for every normalized exhaustion -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1710000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Bump

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Set
open Coherence
variable {R T : LocRingSpC} {x : R.space} {K : Set R.space}

open Oka.Stein Oka.Grauert.Leray
open ANNS.ChapterIII.Bumping ANNS.ChapterIII.Bumping.Support
open Exceptional Contraction Exhaustion Plurisubharmonic.Space
variable {v : R.space → ℝ} {a b c : ℝ} {q : ℕ}
variable (h : IsComplexSpace R) (m : IsComplexManifold R)
variable {Z : Set R.space} {V : Opens R.space} {f : R ⟶ T}
include m

/-- All positive levels are allowed if the coefficients are already defined
    on the level. No regularity assumption on the value is needed. -/
theorem rossi (p : IsContraction f) (t : Normalized h (exceptional f) v) (i : 0 < b) :
    RossiOn h (exceptional f) (sublevel t.continuous b) := by
  have j : exceptional f ⊆ (sublevel t.continuous b : Set R.space) :=
    fun x hx => ((t.zero x).mpr hx).trans_lt i
  intro M a q k
  exact Contraction.rossi_open h p.toIsReduction (fun _ hy => not_not.mp hy) j p.finite
    (normalized_convex h m t i) a k

/-- Every prescribed neighbourhood of the exceptional set contains the
    closures of all sufficiently small levels, uniformly in the sheaf. -/
theorem rossi_small (p : IsContraction f) (t : Normalized h (exceptional f) v)
    (w : exceptional f ⊆ (V : Set R.space)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ →
      exceptional f ⊆ {x | v x < ε} ∧ IsCompact (closure {x | v x < ε}) ∧
      closure {x | v x < ε} ⊆ V ∧ RossiOn h (exceptional f) (sublevel t.continuous ε) := by
  obtain ⟨δ,z,q⟩ := t.fundamental w
  refine ⟨δ,z,fun ε k j => ?_⟩
  obtain ⟨u,c,l⟩ := q ε k j
  exact ⟨u,c,l,rossi h m p t k⟩

/-- Intrinsic formulation, independent of a choice of contraction. -/
theorem intrinsic_rossi (s : StronglyOneConvex h)
    (t : Normalized h (compactLocus R) v) (i : 0 < b) :
    RossiOn h (compactLocus R) (sublevel t.continuous b) := by
  obtain ⟨T,f,p⟩ := (strong_iff_contraction h m).mp s
  have l := p.locus h
  have t' : Normalized h (exceptional f) v := l ▸ t
  intro M a q k
  have A := rossi h m p t' i a k
  change ∃ N : ℕ, 0 < N ∧ ∀ μ ≥ N, Function.Injective
    (Rossi.restriction (open_complex h (sublevel t.continuous b))
      (Subtype.val ⁻¹' compactLocus R) M μ q)
  exact (congrArg (fun Z => ∃ N : ℕ, 0 < N ∧ ∀ μ ≥ N, Function.Injective
    (Rossi.restriction (open_complex h (sublevel t.continuous b))
      (Subtype.val ⁻¹' Z) M μ q)) l).mpr A

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Bump


