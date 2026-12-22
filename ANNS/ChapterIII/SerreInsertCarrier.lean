module

public import ANNS.ChapterIII.SerreBundleCurrent

/-! # ANNS III.2.132. Compact control inside the display and stability under the differential. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2350000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.SupportDuality

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 7900
set_option synthInstance.maxHeartbeats 310000
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set Function
open ComplexGeometry ComplexGeometry.HolBundle ComplexGeometry.HolBundle.Presentation
open scoped Topology Manifold ContDiff Classical CousinData.Vector Bundle
open Atlas Bundle
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r : ℕ}
variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]
variable {P : Presentation A V r} (C : FormTopology.Cover P)
open Hodge Hodge.DisplayProbe Hodge.DisplayProbe.LaplaceChart FormTopology LocalDolbeault
open Bidegree Bidegree.WithFrame Positivity TensorProduct
open scoped TensorProduct Pointwise
variable [T2Space X] (L : CompactExhaustion X) {p q : ℕ}
    (a : P.Inside ⊤)
open Plurisubharmonic.PotentialCurrent AnalyticGeometry.Integration.Restriction
open Bidegree.Frame

theorem testInsert_carried (i : Fin r) (η : Tests a.val.domain) (p q : ℕ) :
    ∃ K : Compacts X, (K : Set X) ⊆ a.val.base ∧
      C.into p q L (testInsert C L a p q i η) ∈ C.fixed p q K := by
  let S (J : Index p a.val.dim) (K : Index q a.val.dim) :=
    a.val.e.symm '' tsupport ⇑(readCoeff J K η : Test a.val.domain)
  have sc (J K) : IsCompact (S J K) :=
    carrier_compact a (readCoeff J K η).hasCompactSupport (readCoeff J K η).tsupport_subset
  let M : Compacts X := ⟨⋃ J, ⋃ K, S J K,isCompact_iUnion fun J => isCompact_iUnion (sc J)⟩
  refine ⟨M,?_,?_⟩
  · refine iUnion_subset fun J => iUnion_subset fun K => ?_
    rintro _ ⟨z,hz,rfl⟩
    exact a.val.from_domain ((readCoeff J K η).tsupport_subset hz)
  · simp only [testInsert,LinearMap.sum_apply,LinearMap.comp_apply,
      ContinuousLinearMap.coe_coe,map_sum,into_probeLF]
    refine Submodule.sum_mem _ fun J _ => Submodule.sum_mem _ fun K _ => ?_
    exact probe_in_fixed C a _ _ M (fun _ h => mem_iUnion₂.mpr ⟨J,K,h⟩)

theorem dCompact_fixed (K : Compacts X) {u : C.LF p q L}
    (h : C.into p q L u ∈ C.fixed p q K) :
    C.into p (q+1) L (C.dCompact p L q u) ∈ C.fixed p (q+1) K := by
  change P.restrictForm p q (show Cover.outside K ≤ ⊤ from le_top) (readLF C L p q u) = 0 at h
  change P.dbar (Cover.outside K) p q
    (P.restrictForm p q (show Cover.outside K ≤ ⊤ from le_top) (readLF C L p q u)) = 0
  rw [h,map_zero]

theorem atLF_formula (u : C.LF p q L) {x : X} (hx : x ∈ a.val.base) (i : Fin r) :
    atLF C L p q a.val x i u =
      evaluate a.val.domain (a.val.e x) ((readLF C L p q u).val a i) := by
  exact Form.point_eq _ a.val a.property hx i

end ANNS.ChapterIII.SupportDuality

