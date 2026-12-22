module

public import ANNS.ChapterIII.MarkedContactChart

/-! # ANNS III.2.71–72. Smoothness and uniform stopping near any point of exact positive order on a surface -/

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
variable {W : Set M.ideal.object.space}
variable {K : Set R.space}
open Dimension

theorem ContactChart.surface (c : ContactChart A n M C) (hd : ∀ x, localDim R x ≤ 2) :
    Smooth R (locus A.ideal (n+1)) ∧ ∀ K : Set R.space, IsCompact K →
      ∃ k, FullBound A (n+1) K k := by
  have b := c.data
  rcases c.cases with v|v
  · refine ⟨?_,fun _ _ => ⟨1,b.bound_one v⟩⟩
    rw [b.subset.antisymm v]
    exact b.equation.smooth b.manifold
  have d : ∀ y, localDim M.ideal.object y ≤ 1 := by
    simpa using b.equation.dim_le b.manifold (d := 1) (by simpa using hd)
  have p := factorial_pos (n+1)
  refine ⟨b.smooth_iff.mpr ?_,?_⟩
  · exact (Curve.thin (example_2_31_i b.space) d
      (analytic_locus b.space (C.pull _).finite _) (dense_locus v p)).2
  intro K hc
  have hK := M.ideal.presentation.closed.isProperMap.isCompact_preimage hc
  obtain ⟨k,h⟩ := curve_uniform b.space d v p hK
  exact ⟨k,b.full_bound v h⟩

theorem surface_point (g : IsComplexManifold R) (hd : ∀ x, localDim R x ≤ 2)
    (o : SurfaceDescent.HasOrder (A.atPoint x) (n+1)) :
    (∃ d, SmoothLocus.At R (locus A.ideal (n+1)) x d) ∧
      ∃ k, ∀ᶠ y in 𝓝 x, FullBound A (n+1) {y} k := by
  obtain ⟨T,i,hi,y,N,E,rfl,c⟩ := contact_chart g o
  have h := OpenRestriction.manifold i g
  have t : ∀ z, localDim T z ≤ 2 := by
    intro z
    rw [(Route.chart i).localDim g]
    exact hd _
  obtain ⟨s,d⟩ := c.surface t
  rw [A.locus_pull] at s
  obtain ⟨k,hs⟩ := s.2 y o.bound
  let _ := remark_2_30 (example_2_31_i h)
  obtain ⟨K,hK,mem⟩ := exists_compact_mem_nhds y
  obtain ⟨m,hm⟩ := d K hK
  exact ⟨⟨k,(SmoothLocus.open_iff i _).mpr hs⟩,m,FullBound.near_open i hm mem⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
