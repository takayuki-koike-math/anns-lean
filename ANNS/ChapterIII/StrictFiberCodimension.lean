module

public import ANNS.ChapterIII.StrictFiberManifold

/-! # ANNS III.2.71–72. Smooth inverse images with unchanged codimension under projection -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1560000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Product

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L N : LocRingSpC}
variable (P : Data R T)

open Cartier Cartier.Pullback Modification

open ANNS.ChapterIII.Coherence
variable {J : DefiningIdeal T}

open LocalCoordinates LocalComparison Atlas ANNS.ChapterIII.ComplexTangent
open IdentityGluing
attribute [local instance] OpenLift.incl_open
variable {m r n : ℕ} {Ω : Opens (H m)} {Δ : Opens (H r)} {U : Opens (H (m+r))}

open AnalyticGeometry.Codimension
variable {W : Set T.space} {x : P.obj.space}

theorem Data.fiber_dimension (h : IsComplexSpace R) (hr : Reduced R) (k : IsComplexSpace T)
    (hw : AnalyticSubset T W) (hl : ModeledAt R (P.left.val.base x) m)
    (hs : SmoothLocus.At T W (P.right.val.base x) n) :
    SmoothLocus.At P.obj (P.right.val.base ⁻¹' W) x (m+n) := by
  obtain ⟨_,hc,r',_⟩ := Reduction.canonical k hw
  obtain ⟨Q⟩ := exists_data h hr hc r'
  obtain ⟨p,hp,hm⟩ := hs
  obtain ⟨q,hq,hq',he⟩ := P.subset_point Q x p hp
  have h₁ : ModeledAt R (Q.left.val.base q) m := by rw [hq]; exact hl
  have h₂ : ModeledAt (vanishing T W).object (Q.right.val.base q) n := by rw [hq']; exact hm
  rw [← he]
  exact P.fiber_at Q h hr k hw q (Q.dimension h₁ h₂)

theorem Data.preimage (h : IsComplexManifold R) (k : IsComplexSpace T) (hw : Smooth T W) :
    Smooth P.obj (P.right.val.base ⁻¹' W) := by
  refine ⟨analytic_preimage hw.1 _,fun x hx => ?_⟩
  obtain ⟨m,hl⟩ := h.chart (P.left.val.base x)
  obtain ⟨n,hn⟩ := hw.2 _ hx
  exact ⟨_,P.fiber_dimension (example_2_31_i h) (Components.manifold_reduced h) k hw.1 hl hn⟩

theorem Data.fiber_codim (h : IsComplexManifold R) (k : IsComplexManifold T) (hw : Smooth T W)
    (hx : P.right.val.base x ∈ W) :
    Codimension.atPoint P.obj (P.right.val.base ⁻¹' W) x =
      Codimension.atPoint T W (P.right.val.base x) := by
  obtain ⟨m,hl⟩ := h.chart (P.left.val.base x)
  obtain ⟨r,hd⟩ := k.chart (P.right.val.base x)
  obtain ⟨n,hn⟩ := hw.2 _ hx
  have he := P.fiber_dimension (example_2_31_i h) (Components.manifold_reduced h)
    (example_2_31_i k) hw.1 hl hn
  rw [atPoint_eq (Dimension.smooth (P.dimension hl hd)) he.dimension,
    atPoint_eq (Dimension.smooth hd) hn.dimension]
  omega

theorem Data.pure_codim (h : IsComplexManifold R) (k : IsComplexManifold T) (hw : Smooth T W)
    (hd : PureCodim T W r) : PureCodim P.obj (P.right.val.base ⁻¹' W) r :=
  fun _ hx => (P.fiber_codim h k hw hx).trans (hd _ hx)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Product
