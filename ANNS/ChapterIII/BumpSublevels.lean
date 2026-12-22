module

public import ANNS.ChapterIII.BumpInterval

/-! # ANNS III.2.175 and 181. Finite cohomology and restriction across critical values -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1490000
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

open ANNS.ChapterIII.Bumping.Support
open Contraction (sublevel)
open Exhaustion (Exhausts)
open Plurisubharmonic.Space
variable {v : R.space → ℝ} {a b c : ℝ} {q : ℕ}

theorem restriction_comp (i : U ≤ V) (j : V ≤ W) (x : H M W q) :
    restriction h M (i.trans j) q x = restriction h M i q (restriction h M j q x) :=
  restrictDerived_comp (X := OkaSpace.analytic h) (M := M) i j x

include m

theorem controlled_finite (z : Controlled (ThickModel.functions h) U) (p : 0 < q) :
    let _ := scalars M U q
    let _ := topology M U q
    FiniteDimensional ℂ (H M U q) ∧ T2Space (H M U q) := by
  obtain ⟨V,r,i⟩ := z.enlarge
  exact finite_hausdorff h m z.local_stein z.compact i r p

theorem passage_surjective (r : Passage (ThickModel.functions h) U V) (p : 0 < q) :
    Function.Surjective (restriction h M r.le q) := by
  induction r with
  | refl => exact surjective h m (.refl _) p
  | step s u i g j f _ => exact surjective h m (.step f (s.stein g j) (s.stein u i)) p
  | shrink _ i j ih =>
    intro x
    obtain ⟨y,rfl⟩ := ih x
    exact ⟨restriction h M j q y,(restriction_comp h i j y).symm⟩
  | trans u w r s =>
    intro x
    obtain ⟨y,rfl⟩ := r x
    obtain ⟨z,rfl⟩ := s y
    exact ⟨z,restriction_comp h u.le w.le z⟩

variable (r : IsComplexManifold R)

/-- Finiteness at a single level. The differential may vanish anywhere
    in the level set, and the sublevel may be disconnected or empty. -/
theorem sublevel_finite (d : Continuous v) (e : Exhausts v)
    (s : ∀ x, v x = c → CkStrictAt (ThickModel.functions (example_2_31_i r)) 2 v x)
    (p : 0 < q) :
    let _ := scalars M (sublevel d c) q
    let _ := topology M (sublevel d c) q
    FiniteDimensional ℂ (H M (sublevel d c) q) ∧ T2Space (H M (sublevel d c) q) := by
  let := r.hausdorff
  exact controlled_finite _ m (controlled_of_strict (coordinates r) d e s) p

/-- Extension over the entire band, on the actual right derived functors
    for the two restricted spaces. -/
theorem sublevel_surjective (d : Continuous v) (e : Exhausts v)
    (s : CkStrictOn (ThickModel.functions (example_2_31_i r)) 2 v (v ⁻¹' Icc a b))
    (i : a ≤ b) (p : 0 < q) :
    Function.Surjective (restriction (example_2_31_i r) M
      (show sublevel d a ≤ sublevel d b from fun _ j => lt_of_lt_of_le j i) q) := by
  let := r.hausdorff
  exact passage_surjective _ m (passage (coordinates r) d e s i) p

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Bump
