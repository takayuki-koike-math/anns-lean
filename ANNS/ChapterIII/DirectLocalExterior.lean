module

public import ANNS.ChapterIII.FrameTestComplex
public import ANNS.ChapterIII.MultiplyTests
public import ANNS.ChapterIII.PositiveTestRestriction
public import ANNS.ChapterIII.OpenRealTest
public import ANNS.ChapterIII.PullDolbeault
public import ANNS.ChapterIII.HolomorphicJacobian

/-! # ANNS III.2, (204). Realization of the differential on an arbitrary open set. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2280000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.RegularIntegration

open ANNS.ChapterIII ComplexTangent TopologicalSpace Filter Set
open Bidegree Bidegree.WithFrame Jacobian Plurisubharmonic.Representation
open scoped Topology ContDiff TensorProduct
variable {n k : ℕ} {U V : Opens (H n)} {x : H n}

/-- The exterior derivative of a local scalar form depends on its germ. -/
theorem exterior_congr {α β : Local U} (hx : x ∈ U)
    (he : ∀ᶠ y in 𝓝 x, evaluate U y α = evaluate U y β) :
    evaluate U x (d (direction U) α) = evaluate U x (d (direction U) β) := by
  obtain ⟨S,hs,ho,hm⟩ := mem_nhds_iff.mp (he.and (eventually_mem_set.mpr (U.isOpen.mem_nhds hx)))
  let W : Opens (H n) := ⟨S,ho⟩
  let r : Substitution id W U := ⟨fun _ _ => analyticAt_id,fun _ hy => (hs hy).2⟩
  have hi (u : Local U) {z : H n} (hz : z ∈ W) :
      evaluate W z (r.pullForm u) = evaluate U z u := by
    rw [r.pullForm_apply _ hz,hol_id,back_one]
    rfl
  have eq : r.pullForm α = r.pullForm β := by
    apply evaluate_ext
    intro y hy
    rw [hi α hy,hi β hy]
    exact (hs hy).1
  rw [← hi (d (direction U) α) hm,← hi (d (direction U) β) hm,r.pullForm_d,r.pullForm_d,eq]

theorem germ_test (u : Local U) (hx : x ∈ U) :
    ∃ η : Field (Test U) n, ∀ᶠ y in 𝓝 x, evaluate U y (includeForm U η) = evaluate U y u := by
  obtain ⟨L,hl,hi,ho⟩ := exists_compact_between (isCompact_singleton (x := x))
    U.isOpen (singleton_subset_iff.mpr hx)
  obtain ⟨φ,_,he⟩ := bump hl ho
  refine ⟨Frame.multiply u (complexify U φ ⊗ₜ[ℂ] (1 : Alg n)),?_⟩
  filter_upwards [show L ∈ 𝓝 x from mem_interior_iff_mem_nhds.mp (hi (mem_singleton x))]
    with z hz
  rw [Frame.include_ev,Frame.ev_multiply,Frame.ev_simple,complexify_eval,he z hz,
    Complex.ofReal_one,one_smul,mul_one]

/-- Realization in degree k intertwines d with the exterior derivative
at every point of the chart, without a support condition on the form. -/
theorem scalar_exterior (k : ℕ) (u : Local U) (hx : x ∈ U) :
    extDeriv (fun z => Frame.realize k (evaluate U z u)) x =
      Frame.realize (k+1) (evaluate U x (d (direction U) u)) := by
  obtain ⟨η,he⟩ := germ_test u hx
  have ht : Frame.form k η =ᶠ[𝓝 x] fun z => Frame.realize k (evaluate U z u) := by
    filter_upwards [he] with y hy
    rw [Frame.form,← Frame.include_ev,hy]
  have hd : includeForm U (onTests U .hol η + onTests U .anti η) =
      d (direction U) (includeForm U η) := by
    rw [map_add,includeForm_derivative,includeForm_derivative]
    rfl
  rw [← ht.extDeriv_eq,Frame.form_d,Frame.form,← Frame.include_ev,hd,exterior_congr hx he]

end ANNS.ChapterIII.RegularIntegration
