module

public import ANNS.ChapterIII.AnalyticPolynomialArrangements
public import ANNS.ChapterIII.ClosedComplexSpace

/-! # III.2.55 inside a possibly nonreduced closed complex space

A family of intersections in an ambient triangulation gives simultaneous
closed faces on any embedded copy of its selected subcomplex. This also
handles nilpotent thickenings with the specified support.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000

open Set Function Topology TopologicalSpace ANNS.ChapterII.Ringed
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry

open SimplicialStars Triangulations ANNS.ChapterIII.ComplexTangent

/-- Retain one triangulation for all traces. The topology on the source
must be the one induced by the embedding. -/
theorem Triangulates.trace_cells {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {S : Set Y} {m : ℕ} {D : Fin m → Set Y} {e : X → Y}
    (h : Triangulates S (fun j => S ∩ D j)) (he : IsEmbedding e) (hr : range e = S) :
    ∃ κ : Type, ∃ T : Triangulation X κ, ∀ j, OnFaces T (e ⁻¹' D j) := by
  obtain ⟨c,t,U,_,_,_,_,_,_,_,T,_,ht⟩ := h
  let u : X ≃ₜ S := he.toHomeomorph.trans (Homeomorph.setCongr hr)
  refine ⟨_,along u T,fun j => ?_⟩
  have hj := (OnFaces.of_subcomplex (ht j)).preimage u
  have eq : u ⁻¹' ((Subtype.val : S → Y) ⁻¹' (S ∩ D j)) = e ⁻¹' D j :=
    Set.ext fun x => and_iff_right (show e x ∈ S from hr.le (mem_range_self _))
  rw [eq] at hj
  exact hj

namespace PolynomialSystem

variable {k m : ℕ} {V : Opens (H k)} {P : Fin k → Polynomial ℂ}
    {a : Fin k → ℂ} {c : ℂ}

def cut (J : DefiningIdeal (Atlas.domain V).object) (P : Fin k → Polynomial ℂ)
    (b : Fin k → ℂ) (d : ℂ) : Set J.base :=
  J.j ⁻¹' locus V P b d

abbrev cutIdeal (J : DefiningIdeal (Atlas.domain V).object) (P : Fin k → Polynomial ℂ)
    (b : Fin k → ℂ) (d : ℂ) := vanishing J.object (cut J P b d)

/-- The space with the given support need not be reduced. The selected
subset and its analytic subsets are actual pullbacks on successive spaces. -/
theorem closed_system (J : DefiningIdeal (Atlas.domain V).object)
    (hj : J.IsCoherent) (hs : J.support = locus V P a c) (hp : ∀ i, 0 < (P i).natDegree)
    (b : Fin k → ℂ) (d : ℂ) (u : Fin m → Fin k → ℂ) (v : Fin m → ℂ) :
    let K := cutIdeal J P b d
    IsComplexSpace J.object ∧ AnalyticSubset J.object (cut J P b d) ∧
    (∀ j, AnalyticSubset K.object (K.j ⁻¹' cut J P (u j) (v j))) ∧
    Triangulates (cut J P b d)
      (fun j => K.j '' (K.j ⁻¹' cut J P (u j) (v j))) := by
  let K := cutIdeal J P b d
  have hR := J.closed_space (example_2_31_i (Atlas.domain V).manifold) hj.1
  let _ : T2Space J.object.space := hR.hausdorff
  let _ : T2Space J.base := hR.hausdorff
  have hc (b' : Fin k → ℂ) (d' : ℂ) : AnalyticSubset J.object (cut J P b' d') :=
    analytic_preimage (analytic V P b' d') J.inclusionMap
  refine ⟨hR,hc b d,fun j => analytic_preimage (hc (u j) (v j)) K.inclusionMap,?_⟩
  let U : Fin (m+1) → Fin k → ℂ := Fin.cons b u
  let W : Fin (m+1) → ℂ := Fin.cons d v
  let D := fun j : Fin (m+1) => locus V P (U j) (W j)
  have h : Triangulates (locus V P a c) (fun j => locus V P a c ∩ D j) :=
    CoordinatePolynomial.ambient_system V.isOpen hp a c U W
  obtain ⟨_,T,ht⟩ := h.trace_cells J.inclusion_closed.isEmbedding (J.inclusion_range.trans hs)
  have hb : OnFaces T (cut J P b d) := ht 0
  have hu (j) : OnFaces T (cut J P (u j) (v j)) := by
    have he : D (Fin.succ j) = locus V P (u j) (v j) := by simp only [D,U,W,Fin.cons_succ]
    have hh := ht (Fin.succ j)
    rw [he] at hh
    exact hh
  have eq : (fun j => K.j '' (K.j ⁻¹' cut J P (u j) (v j))) =
      (fun j => cut J P b d ∩ cut J P (u j) (v j)) := by
    funext j
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨(support_vanishing (hc b d)).le y.property,hy⟩
    rintro ⟨hx,hy⟩
    exact ⟨⟨x,(support_vanishing (hc b d)).ge hx⟩,hy,rfl⟩
  change Triangulates (cut J P b d) (fun j => K.j '' (K.j ⁻¹' cut J P (u j) (v j)))
  rw [eq]
  exact OnFaces.triangulates (X := J.base) hb (fun j => hb.inter (hu j))
    (fun _ => inter_subset_left)

end PolynomialSystem
end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
