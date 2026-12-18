module

public import ANNS.ChapterIII.DifferentialRules
public import ANNS.ChapterIII.LiftedParameters

/-! # ANNS III.2.52. At a smooth quotient the kernel injects into parameter space -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Jacobian

open IsLocalRing Dimension
open scoped ENat

variable {p : D} {S : Set D} {W : Opens D} {r d : ℕ}

open Module

abbrev Rows (p : D) (s : Fin m → LocalRing (model D) p) : H n →L[ℂ] H m :=
  ContinuousLinearMap.pi fun i ↦ differential p (s i)

def nullity (p : D) (s : Fin m → LocalRing (model D) p) : ℕ :=
  finrank ℂ (LinearMap.ker (Rows p s).toLinearMap)

theorem ranks (p : D) (s : Fin m → LocalRing (model D) p) :
    finrank ℂ (LinearMap.range (Rows p s).toLinearMap) + nullity p s = n := by
  change _ + finrank ℂ (LinearMap.ker (Rows p s).toLinearMap) = _
  rw [LinearMap.finrank_range_add_finrank_ker]
  simp [H]

theorem le_tangent (p : D) (s : Fin m → LocalRing (model D) p) (v : H n)
    (he : Ideal.span (range s) ≤ maximalIdeal (LocalRing (model D) p))
    (hv : Rows p s v = 0) : Ideal.span (range s) ≤ tangentIdeal p v := by
  rw [Ideal.span_le]
  rintro _ ⟨j,rfl⟩
  exact ⟨he (Ideal.subset_span (Set.mem_range_self j)),congrFun hv j⟩

theorem tangent_inject (p : D) (s : Fin m → LocalRing (model D) p)
    (t : Fin d → LocalRing (model D) p)
    (he : maximalIdeal (LocalRing (model D) p) = Ideal.span (range t) ⊔ Ideal.span (range s)) :
    nullity p s ≤ d := by
  let K := LinearMap.ker (Rows p s).toLinearMap
  let j := (Rows p t).toLinearMap.comp K.subtype
  have hj : Function.Injective j := by
    refine (injective_iff_map_eq_zero _).mpr fun v hv ↦ Subtype.ext ?_
    apply tangent_zero (p := p)
    rw [he]
    exact sup_le (le_tangent p t v.val (le_sup_left.trans he.ge) hv)
      (le_tangent p s v.val (le_sup_right.trans he.ge) v.property)
  simpa only [H,Module.finrank_pi,Fintype.card_fin] using
    (show nullity p s ≤ finrank ℂ (H d) from LinearMap.finrank_le_finrank_of_injective hj)

theorem necessary (J : DefiningIdeal (model D)) (q : J.base)
    (s : Fin m → LocalRing (model D) q.val) (hs : J.atPoint q.val = Ideal.span (range s))
    (h : ModeledAt J.object q d) : nullity q.val s ≤ d := by
  obtain ⟨t,he⟩ := lifts J q h
  rw [hs] at he
  exact tangent_inject q.val s t he

end Jacobian

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
