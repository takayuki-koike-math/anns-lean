module

public import ANNS.ChapterIII.SamuelNearCover

/-! # ANNS III.2.71–72. Open changes in the ambient space and in the target -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1460000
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

theorem Cover.cleared (a : Cover Γ A n K p₀ X) (e : locus A.ideal 2 ⊆ Kᶜ) :
    ∀ y ∈ X ∩ singular T, EmbeddingAtMost T y n := by
  rintro y ⟨u,hy⟩
  by_contra w
  obtain ⟨x,hx,rfl⟩ := a.hits ⟨u,hy,w⟩
  have t : x ∈ p₀.val.base ⁻¹' large T n := ⟨hy,w⟩
  rw [← a.size.high_eq a.sheets] at t
  exact e t hx

theorem Cover.chart (u : Cover Γ A n K p₀ X)
    (α : S ⟶ R) [LocallyRingedSpace.IsOpenImmersion α.val] (v : K ⊆ range α.val.base) :
    ∃ q : (A.pull α).carrierSpace ⟶ T,
      Cover (Γ.carry α) (A.pull α) n (α.val.base ⁻¹' K) q X := by
  obtain ⟨f,hf,e⟩ := carrier_open A α
  refine ⟨f ≫ p₀,u.size.pull α,compact_preimage_open α v u.compact,
    Comparisons.Generated.chart u.generated α,Comparisons.Keeps.pull u.keeps u.generated (.chart α),
    u.target,u.reduced,u.sheets.restrict f,u.synced.chart f e,u.subsetCompact,?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := u.hits hy
    obtain ⟨z,hz⟩ := v hx
    have w : z ∈ (A.pull α).ideal.support := by
      rw [A.support_pull,mem_preimage,hz]
      exact A.embed_range.le ⟨x,rfl⟩
    obtain ⟨t,ht⟩ := (A.pull α).embed_range.ge w
    have l : f.val.base t = x :=
      A.embed_inj ((map_comp _ _ e t).trans ((congrArg α.val.base ht).trans hz))
    exact ⟨t,by rw [mem_preimage,mem_preimage,ht,hz]; exact hx,congrArg p₀.val.base l⟩

theorem large_preimage (j : L ⟶ T) [LocallyRingedSpace.IsOpenImmersion j.val] (n : ℕ) :
    j.val.base ⁻¹' large T n = large L n := by
  rw [large,preimage_inter,SingularLocus.preimage_open,large]
  exact congrArg (singular L ∩ ·)
    (Set.ext fun _ => not_congr (EmbeddingAtMost.open_iff j))

theorem sheets_target [LocallyRingedSpace.IsOpenImmersion j.val] {q : S ⟶ L}
    (a : OpenSheets ρ) (e : q ≫ j = ρ) : OpenSheets q := by
  intro x
  obtain ⟨G,i,h,k,t⟩ := a x
  exact ⟨G,i,h,open_of_comp (i := j) _ (by rw [Category.assoc,e]; exact k),t⟩

theorem synced_target [LocallyRingedSpace.IsOpenImmersion j.val] {q : A.carrierSpace ⟶ L}
    (a : Synced (A := A) Γ p₀) (e : q ≫ j = p₀) : Synced (A := A) Γ q := by
  subst p₀
  intro x y he b
  obtain ⟨G,i,l,d,t,w,g,k⟩ := a x y (congrArg j.val.base he) b
  exact ⟨G,i,l,d,t,w,fun z v u r s => (embedding j).injective (g z v u r s),k⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CompactPart
