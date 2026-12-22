module

public import ANNS.ChapterIII.SamuelNearPrepare

/-! # ANNS III.2.71–72. Blow-up of the shrunk target, preserving representatives above the chosen set -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1680000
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

theorem Cover.stage (u : Cover Γ A n K p₀ X)
    (f₀ : large T n ⊆ range p₀.val.base) (b : Stage α Z)
    (r : Z ⊆ locus A.ideal 2) (w : Γ.Fixed Z) :
    ∃ (L : LocRingSpC) (l : L ⟶ T) (V : Set T.space)
      (g : (A.properTransform b).carrierSpace ⟶ A.carrierSpace)
      (q : (A.properTransform b).carrierSpace ⟶ L),
      V ⊆ large T n ∧ g ≫ A.embed = (A.properTransform b).embed ≫ α ∧
        OpenSheets.Lift p₀ l g V q := by
  have j := r.trans ((locus_anti A.ideal (by decide : 1 ≤ 2)).trans (locus_one _).le)
  obtain ⟨g,e,v⟩ := A.proper_stage u.size.manifold b j (u.size.center_dense r)
  have s : p₀.val.base '' (A.embed.val.base ⁻¹' Z) ⊆ large T n := by
    rw [image_subset_iff,← u.size.high_eq u.sheets]
    exact preimage_mono r
  rw [← u.synced.saturated w r] at v
  obtain ⟨L,l,q,k⟩ := u.sheets.descend_stage u.target u.reduced
    (large_closed u.target u.reduced n) (large_dense u.target u.reduced n)
    f₀ s v
  exact ⟨L,l,_,g,q,s,e,k⟩

theorem Cover.blow (u : Cover Γ A n K p₀ X)
    (f₀ : large T n ⊆ range p₀.val.base)
    (b : Stage α Z) (r : Z ⊆ locus A.ideal 2) (w : Γ.Fixed Z) :
    ∃ (L : LocRingSpC) (l : L ⟶ T) (V : Set T.space)
      (q : (A.properTransform b).carrierSpace ⟶ L), Stage l V ∧ V ⊆ large T n ∧
      Cover (Γ.carry α) (A.properTransform b) n (α.val.base ⁻¹' K) q (l.val.base ⁻¹' X) := by
  obtain ⟨L,l,V,g,q,t,e,v⟩ := u.stage f₀ b r w
  have c : (Γ.carry α).Keeps (A.properTransform b) := Comparisons.Keeps.proper u.keeps u.generated b w
  have f := A.proper_high u.size.manifold b r
  refine ⟨L,l,V,q,v.base,t,u.size.proper b,b.over.proper.isCompact_preimage u.compact,
    Comparisons.Generated.blow u.generated u.size.manifold b w,c,
    v.base.over.source,v.base.over.sourceReduced,v.local_iso,
    u.synced.blow b w (u.size.proper b).manifold c f e v,
    v.base.over.proper.isCompact_preimage u.subsetCompact,?_⟩
  have a : l.val.base ⁻¹' X ∩ large L n ⊆ l.val.base ⁻¹' (X ∩ large T n) :=
    fun _ h => ⟨h.1,large_above v.base.over t h.2⟩
  refine a.trans ((v.cover_target u.hits).trans (image_mono ?_))
  intro x hx
  change A.embed.val.base (g.val.base x) ∈ K at hx
  rw [map_comp _ _ e] at hx
  exact hx

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CompactPart
