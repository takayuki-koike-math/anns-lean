module

public import ANNS.ChapterIII.JacobianRows
public import ANNS.ChapterIII.IndependentRows

/-! # ANNS III.2.52. Selecting independent linear combinations in the original ideal -/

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

variable (s : Fin m → Sections (model D).space W)

theorem subsystem (J : DefiningIdeal (model D)) (q : J.base) (hq : q.val ∈ W)
    (hs : J.atPoint q.val = generatedAt (R := model D) s hq) :
    ∃ (r : ℕ) (f : H n → H r), n = nullity q.val (germs s hq) + r ∧
      AnalyticAt ℂ f q.val.val ∧ Function.Surjective (fderiv ℂ f q.val.val) ∧
      f q.val.val = 0 ∧ ∀ i (hi : AnalyticAt ℂ (fun z ↦ f z i) q.val.val),
        Oka.germAt (fun z ↦ f z i) q.val.val hi ∈
          Ideal.map (center q.val).toRingHom (J.atPoint q.val) := by
  let L := Rows q.val (germs s hq)
  let r := finrank ℂ (LinearMap.range L.toLinearMap)
  obtain ⟨B,hB⟩ := independent L
  have h := analytic_tuple s hq
  refine ⟨r,B ∘ tuple s,(ranks q.val (germs s hq)).symm.trans (Nat.add_comm _ _),
    (B.analyticAt _).comp h,?_,?_,?_⟩
  · rw [(B.hasFDerivAt.comp _ h.differentiableAt.hasFDerivAt).fderiv,← rows_eq s hq]
    exact hB
  · rw [Function.comp_apply,zero_tuple s J q hq hs,map_zero]
  intro i hi
  let P : H m →L[ℂ] ℂ := (ContinuousLinearMap.proj i : H r →L[ℂ] ℂ).comp B
  refine linear_equation _ q.val.val (tuple s) h (fun j _ ↦ ?_) P
  change Oka.germAt (Euclidean.extend W (s j)) _ (Euclidean.analytic hq (s j)) ∈ _
  rw [← Euclidean.atPoint hq]
  exact Ideal.mem_map_of_mem _ (hs.ge (Ideal.subset_span (Set.mem_range_self j)))

end Jacobian

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
