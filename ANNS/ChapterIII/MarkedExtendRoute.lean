module

public import ANNS.ChapterIII.MarkedExtendData

/-! # ANNS III.2.71–72. Local-to-global extension without adding stages -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked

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

open SurfaceDescent.Curve
open scoped ENat

variable {A B C M H₁ : FiniteIdeal R} {D E N F₁ : FiniteIdeal T} {G : FiniteIdeal S}
variable {h : IsComplexManifold R} {b : Stage π Z}
variable {r : Route π k} {s : Route ρ d}
variable {Y X : Set T.space}
open Nat (factorial factorial_succ factorial_pos)
open SurfaceDescent
variable {K : Set R.space} {P : FiniteIdeal S}
variable {i : S ⟶ R} {j : L ⟶ T} {q : L ⟶ S} {W : Set S.space}
open OpenRestriction
variable {W₀ Z₀ : Set R.space} {A' : FiniteIdeal R}
attribute [local instance] Patch.immersion
open Dimension
variable {δ : Dimension.Value}
variable {g : IsComplexManifold R} {l : ℕ}
open PointPrincipal
open Components

variable {V₁ : Opens M.ideal.object.space}

variable {t : Route q k} {H : FiniteIdeal L}

variable {O : LocRingSpC} {τ : O ⟶ L} {u : Route τ d} {σ : T ⟶ S}

namespace Route

theorem Extension.comp [LocallyRingedSpace.IsOpenImmersion i.val]
    {T' : LocRingSpC} {ρ : T' ⟶ T} {s : Route ρ d}
    {a : Square i q π} {b : Square a.lift τ ρ}
    (e : Extension g a t r) (v : Extension (r.manifold g) b u s) :
    Extension g (a.compose b) (t.comp u) (r.comp s) := by
  refine ⟨⟨e.free,v.free⟩,?_,?_⟩
  · rw [exceptional_comp,exceptional_comp,e.product,v.product,FiniteIdeal.pull_mul,
      ← FiniteIdeal.pull_comp,b.comm.symm,FiniteIdeal.pull_comp]
    rfl
  intro B m H f
  obtain ⟨G,w,z⟩ := f
  obtain ⟨D,hD,rfl⟩ := e.along w
  obtain ⟨E,hE,k⟩ := v.along z
  exact ⟨E,hD.comp hE,k⟩

theorem extend_aux (p : t.Unrestricted) (f : t.Follow G n H) :
    ∀ {R : LocRingSpC} (i : S ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
      (g : IsComplexManifold R) {Z : Set R.space}, AnalyticSubset R Z →
      Z ⊆ range i.val.base → locus G.ideal n ⊆ i.val.base ⁻¹' Z →
      ∃ (T : LocRingSpC) (π : T ⟶ R) (a : Square i q π) (r : Route π k),
        Extension g a t r ∧ Steps π Z k ∧
        (r.exceptionalProduct g).ideal.support ⊆ π.val.base ⁻¹' Z := by
  induction t with
  | chart j =>
    intro R i hi g Z _ _ _
    obtain ⟨b,r,e,w⟩ := extend_chart i g j p
    have z : (r.exceptionalProduct g).ideal.support = ∅ := by rw [w,FiniteIdeal.support_one]
    exact ⟨R,_,b,r,e,Steps.identity (example_2_31_i g) (manifold_reduced g) Z,
      z.le.trans (empty_subset _)⟩
  | @blow S L q W b =>
    intro R i hi g Z hz h d
    obtain ⟨v,_⟩ := f
    have hW := (v.locus_subset b.smooth.1).trans d
    obtain ⟨T,π,c,⟨a⟩⟩ := extend_center i (example_2_31_i g) (manifold_reduced g)
      hz h hW b.over b.smooth (RegularCenter.universal b)
    have e : i.val.base '' W ⊆ Z := image_subset_iff.mpr hW
    refine ⟨T,π,a,_,extend_blow g a c b (preimage_image_eq W (embedding i).injective).symm
      (image_subset_range _ _),Steps.single c e,?_⟩
    rw [exceptional_blow,exceptional_support c]
    exact preimage_mono e
  | comp r s ih il =>
    intro R i hi g Z hz h d
    obtain ⟨p₁,p₂⟩ := p
    obtain ⟨J,u,v⟩ := f
    obtain ⟨T,π,a,w,e,w₁,w₂⟩ := ih p₁ u i g hz h d
    obtain ⟨O,ρ,b,z,k,z₁,z₂⟩ := il p₂ v a.lift (w.manifold g) (analytic_preimage hz π)
      (a.above_support h) (by
        rw [← a.compare_set]
        exact (u.loci (OpenRestriction.manifold i g)).trans (preimage_mono d))
    refine ⟨O,_,a.compose b,_,e.comp k,w₁.comp z₁,?_⟩
    rw [exceptional_comp,FiniteIdeal.support_mul,FiniteIdeal.support_pull]
    exact union_subset (preimage_mono w₂) z₂

end Route

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
