module

public import ANNS.ChapterIII.SamuelNearLog
public import ANNS.ChapterIII.ResolvePullback

/-! # ANNS III.2.71–72. Principalizing on the smooth source and shrinking by properness -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1390000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CompactPart

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC} {n m : ℕ}
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
open PointBlowup ANNS.ChapterIII.ComplexTangent
open QuotientCoherence (germAt germAt_res)
open LocalCoordinates IsLocalRing
open scoped nonZeroDivisors
attribute [local instance] OpenLift.incl_open
variable {Ω : Opens (H m)} {Δ : Opens (H n)}
    {x : R.space} {y : T.space} {U V : Opens R.space}

open ANNS.ChapterIII.Coherence
variable {I : DefiningIdeal R}

open Atlas ChartModel
variable {Z : Set R.space} {r : ℕ}

open AnalyticGeometry.Codimension Crossings

open StrictBlowup
open RegularCenter
open Along
attribute [local instance] IdentityGluing.Square.immersion
variable {π : T ⟶ R} {ρ : S ⟶ T}
variable {J F : DefiningIdeal R} {d k : ℕ} {ι σ : Type}

open SurfaceDescent.Curve SurfaceDescent OpenRestriction PointPrincipal
open Monomial Monomial.Separation Reduction Parallel
open MinimalAmbient
open scoped ENat
variable {A B : FiniteIdeal R} {D : FiniteIdeal T} {G : FiniteIdeal S}
variable {Γ : Comparisons R} {p₀ : A.carrierSpace ⟶ T}
variable {X Y : Set T.space} {K W : Set R.space} {M : Set S.space}
variable {i : S ⟶ R} {j : L ⟶ T} {c : T ⟶ R} {q : S ⟶ L} {l : L ⟶ R}
variable {α : S ⟶ R} {β : L ⟶ T} {O : LocRingSpC} {η : O ⟶ R}

/-- Shrink the base so that principalization upstairs restricts to a
principalization of the entire inverse image of the new base. -/
theorem cut_log (s : Steps π (singular R) n) (a : Over π (singular R))
    [LocallyRingedSpace.IsOpenImmersion j.val] (w : π.val.base ⁻¹' K ⊆ range j.val.base)
    {G : LocRingSpC} {b : G ⟶ L}
    (z : LogResolution (extendIdeal j (extendIdeal π (singularIdeal R))) b) :
    LogNear R K := by
  obtain ⟨U,u,Q,f,d,v,hv,_,t,e⟩ := cut s a w
  obtain ⟨N,η,l,_⟩ := OpenRestriction.log v z
  rw [← extend_comp,← extend_comp,Category.assoc,e,extend_comp,singular_ideal_pull] at l
  have g := space_out (inclusion R U) a.target
  have m := t.over (SingularLocus.analytic g)
    (dense_outside g (ReducedFunctions.reduced_open (inclusion R U) a.targetReduced))
  rw [← singular_support g] at t m
  exact ⟨_,inclusion R U,inferInstance,by rw [OpenLift.incl_range]; exact u,
    N,η ≫ f,resolve_through t m l⟩

theorem refine_near (h : IsComplexSpace R) (hr : Reduced R) (k : IsCompact K)
    (g : IsComplexManifold T) (s : Steps π (singular R) n) : LogNear R K := by
  have a := s.over (SingularLocus.analytic h) (dense_outside h hr)
  have ks := a.proper.isCompact_preimage k
  have hj := extend_coherent π a.source (singular_coherent h)
  have nz : NonzeroOnComponents (extendIdeal π (singularIdeal R)) := by
    apply nonzero_of_dense g
    rw [extend_support,singular_support h,← preimage_compl]
    exact a.dense
  obtain ⟨V,c,L,b,z,_⟩ := Marked.theorem_2_71 g hj nz ks
  exact cut_log (j := inclusion T V) s a (c.trans (OpenLift.incl_range T V).ge) z

theorem log_near (h : IsComplexSpace R) (hr : Reduced R) (k : IsCompact K) : LogNear R K := by
  obtain ⟨T,i,hi,l,S,π,n,g,s⟩ := smoothed h hr k
  exact (refine_near (space_out i h) (ReducedFunctions.reduced_open i hr)
    (compact_preimage_open i l k) g s).open_part l

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CompactPart
