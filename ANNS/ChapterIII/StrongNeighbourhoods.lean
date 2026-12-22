module

public import ANNS.ChapterIII.StrongExhaustion

/-! # ANNS III.2.187. Construction of strong 1-convex neighbourhoods from a contraction -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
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

open Exceptional Contraction

/-- The strong 1-convex neighbourhood condition as stated in III.2.187. -/
def StrongBasis (h : IsComplexSpace R) (Z : Set R.space) : Prop :=
  ∀ V : Opens R.space, Z ⊆ V → ∃ U : Opens R.space, U ≤ V ∧ Z ⊆ U ∧
    StronglyOneConvex (open_complex h U)

/-- Only the degree-one consequence of the global finiteness theorem
    cited at III.2.181 is needed, on opens containing Z. -/
def DegreeOneNear (h : IsComplexSpace R) (Z : Set R.space) : Prop :=
  ∀ U : Opens R.space, Z ⊆ U → StronglyOneConvex (open_complex h U) →
    FiniteDegree (R.restrict U) 1

/-- Cofinal neighbourhoods with a smooth plurisubharmonic exhaustion
    whose zero locus is exactly the given exceptional set. -/
theorem cofinal_normalized (r : Reduced R) (p : Contracts f Z) (l : Z ⊆ V) :
    ∃ U : Opens R.space, U ≤ V ∧ Z ⊆ U ∧ ∃ v : U → ℝ,
      Normalized (open_complex h U) (Subtype.val ⁻¹' Z) v := by
  let := p.complex.hausdorff
  obtain ⟨B,w,t,_⟩ := p.small_target l
  let L : Set T.space := f.val.base '' Z
  obtain ⟨C,i,u,g,a,s⟩ := around_finite (embeddings p.complex) (L := L) (U := B) p.finite w
  let U : Opens R.space := (Opens.map f.val.base).obj C
  have e : ∀ x, x ∈ U ↔ f.val.base x ∈ C := fun _ => Iff.rfl
  obtain ⟨d,b,c⟩ := pull_profile h p.complex r (outside_of_contracts p) p.proper a s e
  refine ⟨U,fun x hx => t (i hx),fun x hx => u (mem_image_of_mem _ hx),fun x : U => g (f.val.base x.val),?_⟩
  have v := normalized_restriction h d b c
  rw [p.saturated] at v
  exact v

/-- The direction from exceptionality has no additional analytic input. -/
theorem strong_of_exceptional (p : IsExceptional R Z) : StrongBasis h Z := by
  obtain ⟨m,b,T,f,d⟩ := p
  intro V l
  obtain ⟨U,i,t,w,c⟩ := cofinal_normalized h (Components.manifold_reduced m) d l
  exact ⟨U,i,t,c.convex (compact_open t b.compact)⟩

theorem of_strong (m : IsComplexManifold R) (p : Candidate R Z)
    (d : DegreeOneNear h Z) (b : StrongBasis h Z) : IsExceptional R Z := by
  apply of_basis m p
  intro V l
  obtain ⟨U,i,t,u⟩ := b V l
  exact ⟨U,i,t,d U t u⟩

theorem criterion (m : IsComplexManifold R) (p : Candidate R Z)
    (d : DegreeOneNear h Z) : IsExceptional R Z ↔ StrongBasis h Z :=
  ⟨strong_of_exceptional h,of_strong h m p d⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Exhaustion

