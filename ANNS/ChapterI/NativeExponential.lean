module

public import ANNS.ChapterI.ExponentialPatch

/-! # I.8.3–6. A single geometric exponential map on an open neighborhood of the zero section -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold

namespace ANNS.NormalGeometry

open Bundle IsManifold
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 65536

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "MI" => 𝓘(ℝ,E)
local notation "TM" => TangentBundle MI M
local notation "TI" => (ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,E))
local notation "TC" => chartAt (ModelProd E E)


variable [FiniteDimensional ℝ E] (g : NativeMetric E M) (p : M)
    {z : TangentBundle 𝓘(ℝ,E) M}

def expDomain := ⋃ a : M, patch g a

theorem domain_open : IsOpen (expDomain g) := isOpen_iUnion (patch_open g)

theorem zero_in_domain : zeroVector p ∈ expDomain g :=
  mem_iUnion.mpr ⟨p,vertical_mem g p _ (zero_mem g p)⟩

/- The value outside the chosen open neighborhood of the zero section is irrelevant. -/
open Classical in
def exponential (z : TangentBundle 𝓘(ℝ,E) M) : M :=
  if h : z ∈ expDomain g then (pathAt g (mem_iUnion.mp h).choose z 1).proj else z.proj

theorem exists_path (hz : z ∈ expDomain g) :
    ∃ c : ℝ → TM, c 0=z ∧ position c 1=exponential g z ∧
      IsMIntegralCurveOn (I:=TI) c (nativeSpray g) Time := by
  rw [exponential,dite_eq_left hz]
  have h := (mem_iUnion.mp hz).choose_spec
  exact ⟨_,path_initial g _ h,rfl,path_isIntegral g _ h⟩

variable [T2Space M]

omit [FiniteDimensional ℝ E] in
theorem tangent_hausdorff : T2Space (TangentBundle 𝓘(ℝ,E) M) := by
  constructor
  intro x y hn
  by_cases hb : x.proj=y.proj
  · have : T2Space (ModelProd E E) := inferInstanceAs (T2Space (E × E))
    let e := TC x
    have hx : x ∈ e.source := mem_chart_source _ _
    have hy : y ∈ e.source :=
      (TangentBundle.mem_chart_source_iff _ _).mpr (hb ▸ mem_chart_source E x.proj)
    obtain ⟨u,v,hu,hv,hu',hv',hd⟩ := t2_separation (fun h ↦ hn (e.injOn hx hy h))
    refine ⟨e.source ∩ e ⁻¹' u,e.source ∩ e ⁻¹' v,?_,?_,⟨hx,hu'⟩,⟨hy,hv'⟩,?_⟩
    · exact e.continuousOn.isOpen_inter_preimage e.open_source hu
    · exact e.continuousOn.isOpen_inter_preimage e.open_source hv
    · exact (hd.preimage e).mono inter_subset_right inter_subset_right
  · obtain ⟨u,v,hu,hv,hu',hv',hd⟩ := t2_separation hb
    have hc := FiberBundle.continuous_proj (F:=E) (E:=fun x : M ↦ TangentSpace MI x)
    exact ⟨_,_,hu.preimage hc,hv.preimage hc,hu',hv',hd.preimage _⟩

theorem path_unique {a b : ℝ → TangentBundle 𝓘(ℝ,E) M}
    (ha : IsMIntegralCurveOn (I:=TI) a (nativeSpray g) Time)
    (hb : IsMIntegralCurveOn (I:=TI) b (nativeSpray g) Time) (he : a 0=b 0) : EqOn a b Time := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : T2Space (TangentBundle 𝓘(ℝ,E) M) := tangent_hausdorff
  exact isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless zero_time
    ((nativeSpray_smooth g).of_le (by simp)) ha hb he

theorem exp_on_patch (hz : z ∈ patch g p) :
    exponential g z=(chartAt E p).symm
      ((normal g p).family.endPoint (chartPair (zeroVector p) z)) := by
  obtain ⟨c,hc,he,hs⟩ := exists_path g (z:=z) (mem_iUnion.mpr ⟨p,hz⟩)
  have h := path_unique g hs (path_isIntegral g p hz) (hc.trans (path_initial g p hz).symm)
  rw [← he,position,h one_time,time_one]

theorem exp_vertical {v : E} (hv : v ∈ (expChart g p).source) :
    exponential g (⟨p,v⟩ : TM)=expChart g p v := by
  rw [exp_on_patch g p (vertical_mem g p v hv),← time_one,time_one_vertical]

theorem exp_on_zero : exponential g (zeroVector p)=p := by
  exact (exp_vertical g p (zero_mem g p)).trans (exp_zero g p)

end ANNS.NormalGeometry
