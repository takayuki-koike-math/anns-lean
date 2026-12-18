module

public import Oka.RegularCharts
public import Mathlib.Analysis.Analytic.Inverse
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-! Straightening a local holomorphic retraction and the coordinate-plane criterion for regular points. -/

@[expose] public section
noncomputable section
open Set Filter Polynomial
open scoped Topology ContDiff Classical
namespace Oka.Third
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
open Second FiniteMap
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

variable {Z : Set V} {p : V}

/-- In local biholomorphic coordinates centred at p, the subset is a linear
subspace. Both holomorphy conditions and the equation are germ conditions. -/
def CoordinatePlaneAt (Z : Set V) (p : V) : Prop :=
  ∃ (e : OpenPartialHomeomorph V V) (L : Submodule ℂ V),
    p ∈ e.source ∧ e p = 0 ∧ AnalyticAt ℂ e p ∧ AnalyticAt ℂ e.symm 0 ∧
    ∀ᶠ z in 𝓝 p, z ∈ Z ↔ e z ∈ L

theorem CoordinatePlaneAt.smooth (h : CoordinatePlaneAt Z p) : p ∈ smooth Z := by
  obtain ⟨e,L,hp,h0,he,hi,hz⟩ := h
  obtain ⟨K,hK⟩ := L.exists_isCompl
  let P : V →L[ℂ] V := (L.projection K hK).toContinuousLinearMap
  have ht : (P ∘ e) p = 0 := by simp [h0]
  have ht' : e.symm 0 = p := h0 ▸ e.left_inv hp
  have hP : AnalyticAt ℂ (P ∘ e) p := (P.analyticAt _).comp he
  have ha := hi.comp_of_eq hP ht
  have hm : Tendsto (e.symm ∘ (P ∘ e)) (𝓝 p) (𝓝 p) := by
    simpa only [Function.comp_apply,h0,map_zero,ht'] using ha.continuousAt.tendsto
  have h0' : (P ∘ e) p ∈ e.target := by rw [ht,← h0]; exact e.map_source hp
  refine ⟨hz.self_of_nhds.mpr (by rw [h0]; exact L.zero_mem),_,ha,?_⟩
  filter_upwards [hm.eventually hz,hP.continuousAt.tendsto.eventually (e.open_target.mem_nhds h0'),
    e.open_source.mem_nhds hp,hz] with z hz' ht' hs he'
  constructor
  · apply hz'.mpr
    rw [Function.comp_apply,e.right_inv ht']
    exact Submodule.projection_apply_mem hK _
  · intro h
    have hfix : P (e z) = e z := Submodule.projection_apply_of_mem_left hK (he'.mp h)
    change e.symm (P (e z)) = z
    rw [hfix,e.left_inv hs]

/-- The derivative of a retraction is a projection. Conjugate the retraction to
this projection by a holomorphic map whose derivative at the centre is the identity. -/
theorem coordinatePlaneAt_of_smooth (h : p ∈ smooth Z) : CoordinatePlaneAt Z p := by
  obtain ⟨hp,r,hr,hu⟩ := h
  have h0 := hu.self_of_nhds.2 hp
  have ht : Tendsto r (𝓝 p) (𝓝 p) := by simpa only [h0] using hr.continuousAt.tendsto
  have hrr : r ∘ r =ᶠ[𝓝 p] r := by
    filter_upwards [hu,ht.eventually hu] with z hz hw using hw.2 hz.1
  let A := fderiv ℂ r p
  have hd : HasFDerivAt r A p := hr.differentiableAt.hasFDerivAt
  have hd' : HasFDerivAt r A (r p) := by rwa [h0]
  have hAA : A.comp A = A := (hd'.comp p hd).unique (hd.congr_of_eventuallyEq hrr)
  have hid (x) : A (A x) = A x := DFunLike.congr_fun hAA x
  let F := fun z => z - r z - A (z - r z) + A (r z - p)
  have ha : AnalyticAt ℂ F p := by
    have hx : AnalyticAt ℂ (fun z => z - r z) p := analyticAt_id.sub hr
    exact (hx.sub ((A.analyticAt _).comp hx)).add
      ((A.analyticAt _).comp (hr.sub analyticAt_const))
  have hf : HasFDerivAt F (ContinuousLinearMap.id ℂ V) p := by
    have hx := (hasFDerivAt_id (𝕜 := ℂ) p).sub hd
    have hk := (hx.sub (A.hasFDerivAt.comp p hx)).add (A.hasFDerivAt.comp p (hd.sub_const p))
    convert hk using 1
    · rfl
    · ext v
      change v = v - A v - A (v - A v) + A (A v)
      rw [map_sub,hid,sub_self,sub_zero,sub_add_cancel]
  have hf' : HasStrictFDerivAt F (ContinuousLinearEquiv.refl ℂ V : V →L[ℂ] V) p := by
    have hdF := ha.hasStrictFDerivAt
    rw [hf.fderiv] at hdF
    exact hdF
  let e := hf'.toOpenPartialHomeomorph F
  have he : (e : V → V) = F := hf'.toOpenPartialHomeomorph_coe
  have hs : p ∈ e.source := hf'.mem_toOpenPartialHomeomorph_source
  have he0 : e p = 0 := by simp [he,F,h0]
  have hei : e.symm 0 = p := by rw [← he0,e.left_inv hs]
  refine ⟨e,LinearMap.range A.toLinearMap,hs,he0,he ▸ ha,?_,?_⟩
  · apply e.analyticAt_symm (i := ContinuousLinearEquiv.refl ℂ V)
    · rw [← he0]; exact e.map_source hs
    · rwa [hei,he]
    · rw [hei,he,hf.fderiv]; rfl
  · filter_upwards [hu,hrr,e.open_source.mem_nhds hs,ht.eventually (e.open_source.mem_nhds hs)]
      with z hz hzz hzs hrs
    change r (r z) = r z at hzz
    constructor
    · intro hz'
      refine ⟨z-p,?_⟩
      simp [he,F,hz.2 hz']
    · rintro ⟨w,hw⟩
      change A w = e z at hw
      have hfix : A (e z) = e z := by rw [← hw,hid]
      have heq : e (r z) = A (e z) := by
        rw [he]
        simp only [F,hzz,sub_self,zero_add,map_add,map_sub,hid]
      exact (e.injOn hrs hzs (heq.trans hfix)) ▸ hz.1

theorem smooth_iff_coordinatePlaneAt : p ∈ smooth Z ↔ CoordinatePlaneAt Z p :=
  ⟨coordinatePlaneAt_of_smooth,CoordinatePlaneAt.smooth⟩

/-- The regular locus used by the weak sheaf, expressed in a manifold chart. -/
theorem regularLocus_iff_coordinatePlaneAt {X : Type} [TopologicalSpace X] [ChartedSpace V X]
    {T : Set X} {x : X} : x ∈ regularLocus V T ↔
      CoordinatePlaneAt ((chartAt V x).symm ⁻¹' T) (chartAt V x x) :=
  smooth_iff_coordinatePlaneAt

end Oka.Third
