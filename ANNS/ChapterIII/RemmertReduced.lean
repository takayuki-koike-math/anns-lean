module

public import ANNS.ChapterIII.ContractionReduction
public import ANNS.ChapterIII.ContractionNormal
public import ANNS.ChapterIII.OkaModelValues

/-! # ANNS III.2.183–184. Constructing the Remmert reduction and retaining normality -/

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
open Oka Oka.Grauert Oka.Grauert.AnalyticSpace
open Oka.Stein (Functions)
variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
    [SecondCountableTopology Y] {B : Functions Y} {j : TopCat.of R.space ⟶ TopCat.of Y}
variable (h : IsComplexSpace R) (r : Reduced R) (b : Grauert.Atlas B)
variable (u : Grauert.Map (ReducedFunctions.functions h r) B j)

def toModel : OkaSpace.reduced h r ⟶ ofReduced b :=
  ⟨j,u,liftReduced u,by
    change AnalyticChart.Preserves (liftReduced u) R.scalar b.scalars
    rw [← OkaSpace.reduced_scalars h r]
    exact AnalyticChart.reduced _ _ u⟩

theorem model_stein (s : Stein.IsStein B) : SteinSpace (OkaSpace.object (ofReduced b)) := by
  let D := ReducedFunctions.functions (OkaSpace.complex (ofReduced b)) (OkaSpace.reduced_model b)
  change Convexity.Convex D ∧ Convexity.Separates D
  rw [show D = B from OkaSpace.recover_functions b]
  exact (Convexity.stein_iff b).mp s

theorem model_normal (n : Normalize.Normal B) :
    Normalization.NormalSpace (OkaSpace.object (ofReduced b)) := by
  apply (Normalization.normal_space_iff (OkaSpace.complex (ofReduced b))
    (OkaSpace.reduced_model b)).mpr
  rw [OkaSpace.recover_functions b]
  exact n

include h r in
/-- The original reduced space stays fixed. The Stein target is an ANNS
    complex space, and the isomorphism is induced by the actual projection. -/
theorem remmert (d : HolomorphicallyConvex R) :
    ∃ (T : LocRingSpC) (f : R ⟶ T), IsReduction f ∧ Reduced T ∧
      (Normalization.NormalSpace R → Normalization.NormalSpace T) := by
  let := h.hausdorff
  let := h.countable
  let := remark_2_30 h
  let A := ReducedFunctions.functions h r
  let a := ReducedFunctions.atlas h r
  obtain ⟨l,c,B,u,b,s,t,o,w,i⟩ := Convexity.reduction (A := A) d a
  let f : R ⟶ OkaSpace.object (ofReduced b) := OkaSpace.map (toModel h r b u)
  have k : IsIso (structureMap f) :=
    (iso_iff_bijective f).mpr ((Evaluated.iso_iff u.ringMap).mp i)
  refine ⟨_,f,⟨OkaSpace.complex _,model_stein b s,t,k⟩,OkaSpace.reduced_model b,fun n => ?_⟩
  exact model_normal b (normal_target u a b
    ((Normalization.normal_space_iff h r).mp n) t.isClosedMap o w i)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Contraction
