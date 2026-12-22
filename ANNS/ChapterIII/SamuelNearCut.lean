module

public import ANNS.ChapterIII.SamuelNearOpen

/-! # ANNS III.2.71–72. Restricting a finite sequence to combine successive neighborhood resolutions -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1270000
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

/-- Restrict the whole prefix over a base neighborhood small enough that the
new source maps into the prescribed open set upstairs. -/
theorem cut (s : Steps π (singular R) n) (a : Over π (singular R))
    [LocallyRingedSpace.IsOpenImmersion j.val] (w : π.val.base ⁻¹' K ⊆ range j.val.base) :
    ∃ U : Opens R.space, K ⊆ U ∧ ∃ (S : LocRingSpC) (f : S ⟶ R.restrict U)
      (d : ℕ) (v : S ⟶ L), LocallyRingedSpace.IsOpenImmersion v.val ∧
      d ≤ n ∧ Steps f (singular (R.restrict U)) d ∧ v ≫ j ≫ π = f ≫ inclusion R U := by
  obtain ⟨U,b,c⟩ := shrink_base a.proper w
  obtain ⟨S,f,d,h,t,⟨D⟩⟩ := restrict_steps s (inclusion R U)
  rw [SingularLocus.preimage_open] at t
  obtain ⟨v,k,e⟩ := sub_open D.lift j (by rw [D.full,OpenLift.incl_range]; exact c)
  exact ⟨U,b,S,f,d,v,k,h,t,by rw [← Category.assoc,e,D.comm]⟩

theorem Near.compose (h : Near T (π.val.base ⁻¹' K)) (s : Steps π (singular R) n)
    (a : Over π (singular R)) : Near R K := by
  obtain ⟨L,j,hj,w,G,r,m,g,b⟩ := h
  obtain ⟨U,u,S,f,d,v,hv,_,t,_⟩ := cut s a w
  have e := t.over (SingularLocus.analytic (space_out (inclusion R U) a.target))
    (dense_outside (space_out (inclusion R U) a.target)
      (ReducedFunctions.reduced_open (inclusion R U) a.targetReduced))
  obtain ⟨N,p,k,_,l,mf,_⟩ := smooth_steps v b g
  rw [SingularLocus.preimage_open] at l
  exact ⟨_,inclusion R U,inferInstance,by rw [OpenLift.incl_range]; exact u,N,p ≫ f,d+k,
    mf,t.comp (l.enlarge (Monomial.LocalCrossing.singular_above e Subset.rfl))⟩

theorem Near.stage (h : Near T (π.val.base ⁻¹' K)) (b : Stage π Z) (z : Z ⊆ singular R) :
    Near R K :=
  h.compose (.single b z) (b.over.enlarge (SingularLocus.analytic b.over.target)
    (dense_outside b.over.target b.over.targetReduced) z)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CompactPart
