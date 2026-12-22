module

public import ANNS.ChapterIII.StrongExhaustionCore
public import ANNS.ChapterIII.ExhaustionBall
public import ANNS.ChapterIII.OkaEuclideanModel

/-! # ANNS III.2.152. The negative logarithm on the standard ball in ℂⁿ -/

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

/-- Passage to the given Euclidean coordinates, also in dimension zero. -/
theorem on_domain (D : Opens (H n)) {g : H n → ℝ}
    (s : ContDiffOn ℝ ∞ g D) (b : Strict.StrictOn D (Plane.ofReal g)) :
    CkStrictOn (base (OkaSpace.euclidean D)) ∞ (g ∘ Subtype.val) univ := by
  let A := OkaSpace.euclideanFunctions D
  let P : Opens D := ⊤
  have t : Oka.Grauert.Chart (Oka.Grauert.onOpen A P) A Subtype.val := by
    refine ⟨P.isOpen.isOpenEmbedding_subtypeVal,?_,?_⟩
    · intro V W hv u
      have i : Oka.Stein.Open.up P V ≤ W := by
        rintro _ ⟨x,hx,rfl⟩
        exact hv hx
      exact ⟨Oka.Transfer.ρ A.R i u,fun x _ =>
        A.res i ⟨x.val.val,(Oka.Stein.Open.up_mem P x.val).mpr x.property⟩ u⟩
    · exact fun V u => ⟨Oka.Stein.Open.up P V,u,rfl,fun _ _ => rfl⟩
  apply (same_reduced (OkaSpace.euclidean D) (OkaSpace.euclidean_reduced D)).iff_on.mpr
  intro x _
  exact ⟨⟨P,trivial,n,Subtype.val,t.presentation (OkaSpace.euclidean_presentation D)⟩,
    D,g,D.isOpen,x.property,⟨s,b⟩,.rfl⟩

def euclideanBall (n : ℕ) (R : ℝ) : Opens (H n) :=
  ⟨region 0 (R^2),region_open _ _⟩

theorem strong_ball (n : ℕ) (R : ℝ) :
    StronglyOneComplete (OkaSpace.euclidean (euclideanBall n R)) := by
  let D := euclideanBall n R
  let g := logarithmic (0 : H n) (R^2) 0
  have s : CkStrictOn (base (OkaSpace.euclidean D)) ∞ (g ∘ Subtype.val) univ :=
    on_domain D (log_smooth 0 (R^2) 0) (log_strict 0 (R^2) 0)
  exact ⟨g ∘ Subtype.val,fun x u => (CkStrictAt.split (s x u)).1,
    open_exhausts (U := D) (v := g) (log_compact 0 (R^2) 0),fun x u =>
      Extends.mono (s x u) (fun _ _ _ a => ⟨a.1.of_le (by simp),a.2⟩)⟩

theorem ball_formula (R : ℝ) (z : H n) :
    logarithmic 0 (R^2) 0 z = -Real.log (R^2 - ∑ i, ‖z i‖^2) := by
  simp [logarithmic,barrier,distanceSq,Strict.square,FubiniStudy.sq]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Exhaustion
