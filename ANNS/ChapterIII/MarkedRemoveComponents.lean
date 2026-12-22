module

public import ANNS.ChapterIII.MarkedComponents

/-! # ANNS III.2.71–72. Clearing the clopen part of a coefficient locus in one ambient step -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2250000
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
variable {K : Set R.space}
variable {q : L ⟶ M.ideal.object} {P : FiniteIdeal L} {t : Route q k}
variable {W : Set M.ideal.object.space} {U₀ : Set L.space}

theorem closed_remainder (M : FiniteIdeal R) {W : Set M.ideal.object.space} (v : IsOpen W) :
    IsClosed (M.ideal.support \ M.ideal.inclusionMap.val.base '' W) := by
  let i := M.ideal.inclusionMap
  have h : M.ideal.support \ i.val.base '' W = i.val.base '' Wᶜ := by
    ext x
    constructor
    · rintro ⟨hx,g⟩
      obtain ⟨y,rfl⟩ := M.ideal.inclusion_range.ge hx
      exact ⟨y,fun a => g ⟨y,a,rfl⟩,rfl⟩
    rintro ⟨y,hy,rfl⟩
    refine ⟨M.ideal.inclusion_range.le (mem_range_self y),?_⟩
    rintro ⟨z,hz,e⟩
    exact hy (M.ideal.presentation.closed.injective e ▸ hz)
  rw [h]
  exact M.ideal.presentation.closed.isClosedMap _ v.isClosed_compl

namespace CoefficientTransform
variable (c : CoefficientTransform A n M C)
include c

theorem clear_components (v : IsClopen W)
    (a : M.ideal.inclusionMap.val.base '' W ⊆ locus A.ideal (n+1))
    (d : locus A.ideal (n+1) \ M.ideal.inclusionMap.val.base '' W ⊆ Kᶜ) :
    Clears A (n+1) K 1 := by
  have H := smooth_image M (smooth_clopen c.space v)
  obtain ⟨T,π,b,_⟩ := RegularCenter.step c.manifold H
    (c.dense.mono (compl_subset_compl.mpr (inside_ambient M W)))
  have u := (centre_iff c.manifold A.finite H).mpr a
  refine ⟨T,π,.blow b,_,True.intro,Route.blow_follow b u,?_⟩
  rw [c.remove_open b u (closed_remainder M v.isOpen)]
  exact (image_preimage_subset _ _).trans d

theorem clear_boundary (e : L ≅ M.ideal.object)
    (v : P = (C.pull M.ideal.inclusionMap).pull e.hom)
    (a : ∀ y ∈ locus P.ideal (factorial (n+1)) \ interior (locus P.ideal (factorial (n+1))),
      (e.hom ≫ M.ideal.inclusionMap).val.base y ∉ K) :
    Clears A (n+1) K 1 := by
  let Y := locus P.ideal (factorial (n+1))
  have r : IsComplexManifold L := by
    let _ := iso_open e
    exact OpenRestriction.manifold e.hom c.space
  have d : IsClopen (interior Y) := open_part r (analytic_locus r P.finite _)
  have h : IsClopen (e.hom.val.base '' interior Y) :=
    ⟨(underlyingHomeo e).isClosedMap _ d.isClosed,(underlyingHomeo e).isOpenMap _ d.isOpen⟩
  apply c.clear_components h
  · rw [← c.projected e v,image_image]
    exact image_mono interior_subset
  rw [← c.projected e v,image_image]
  rintro _ ⟨⟨y,hy,rfl⟩,g⟩
  exact a y ⟨hy,fun ht => g ⟨y,ht,rfl⟩⟩

end CoefficientTransform

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
