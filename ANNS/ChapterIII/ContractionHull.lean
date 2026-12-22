module

public import ANNS.ChapterIII.ContractionRestriction

/-! # ANNS III.2.184, 188. Holomorphic hulls and the Stein property of images of saturated opens -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Contraction

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Set
open Coherence
variable {R T : LocRingSpC} {x : R.space} {K : Set R.space}
open SteinFactorization
variable {S W : LocRingSpC} 
variable (h : IsComplexSpace R) (k : IsComplexSpace T) (f : R ⟶ T)
variable (V : Opens R.space) (U : Opens T.space)
variable (e : ∀ x, x ∈ V ↔ f.val.base x ∈ U)

/-- The equality of hulls uses surjectivity on global sections; the
    corresponding inclusion in one direction holds for every morphism. -/
theorem hull_image (o : Function.Surjective f.val.base)
    (l : Function.Surjective (f.val.c.app (op ⊤))) (D : Set T.space) :
    f.val.base '' HolomorphicHull R (f.val.base ⁻¹' D) = HolomorphicHull T D := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩ b z t
    rw [← pull_value f b x]
    exact hx _ z fun y hy => (pull_value f b y).symm ▸ t _ hy
  · intro y hy
    obtain ⟨x,rfl⟩ := o y
    refine ⟨x,fun a z t => ?_,rfl⟩
    obtain ⟨b,rfl⟩ := l a
    rw [pull_value]
    apply hy
    intro w hw
    obtain ⟨u,rfl⟩ := o w
    rw [← pull_value]
    exact t _ hw

theorem convex_image (t : IsProperMap f.val.base) (o : Function.Surjective f.val.base)
    (l : Function.Surjective (f.val.c.app (op ⊤))) (d : HolomorphicallyConvex R) :
    HolomorphicallyConvex T := by
  intro D hD
  rw [← hull_image f o l D]
  exact (d _ (t.isCompact_preimage hD)).image t.continuous

theorem separates_open (s : SeparatesPoints T) : SeparatesPoints (T.restrict U) := by
  intro x y i
  obtain ⟨a,t⟩ := s x.val y.val fun u => i (Subtype.ext u)
  refine ⟨(LocRingSpC.inclusion T U).val.c.app (op ⊤) a,fun j => t ?_⟩
  exact (pull_value (LocRingSpC.inclusion T U) a x).symm.trans
    (j.trans (pull_value (LocRingSpC.inclusion T U) a y))

theorem open_complex (h : IsComplexSpace R) (V : Opens R.space) : IsComplexSpace (R.restrict V) :=
  OkaSpace.complex (Oka.Grauert.AnalyticSpace.OpenPart.space (X := OkaSpace.analytic h) V)

theorem open_reduction (p : IsReduction f) (d : HolomorphicallyConvex (R.restrict V)) :
    IsReduction (restrictTo h k f V U e) := by
  obtain ⟨t,i⟩ := restricted h k f V U e p
  have b := onOpens_projection (OkaSpace.holomorphic h k f) V U e (p.projection h)
  exact ⟨open_complex k U,⟨convex_image _ t b.onto
    (((iso_iff_bijective _).mp i ⊤).surjective) d, separates_open U p.stein.2⟩,t,i⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Contraction
