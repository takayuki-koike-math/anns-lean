module

public import ANNS.ChapterI.PrimalCompactComplex
public import ANNS.ChapterI.LocalSmoothExtension

/-! # I.8.46. One compactly supported representative on a whole vertical strip. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold

namespace ANNS.FlatCylinder

open Bundle CousinData BundleConnection.Primal FormHomotopy CompactCylinder
set_option synthInstance.maxHeartbeats 550000
set_option synthInstance.maxSize 65536
variable {ι E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E:=E) (Fin r → ℂ) (c.NativeFiber (F:=Fin r → ℂ) hc))
    {p : ℕ}

local notation "J" => 𝓘(ℝ,E)
local notation "I₀" => 𝓘(ℝ,ℝ × E)
local notation "Fib" => (Fin r → ℂ)
attribute [local instance] FlatMaps.charts FlatMaps.smooth
local notation "π₀" => (FlatMaps.projection ℝ M)
local notation "C₀" => (Cocycle.pullback c π₀)
local notation "c₀" => (Cocycle.pullback_isFlat c π₀ hc)

open scoped Distributions
open ExteriorDerivative
local notation "D₀" => (product c hc A)
local notation "U₀" => (Set.prod (Ioo (0:ℝ) 1) (univ : Set M))
local notation "S₀" => (supported c hc A univ)
local notation "S₁" => (supported C₀ c₀ D₀ U₀)
local notation "d₀" => (compactD c hc A univ)
local notation "d₁" => (compactD C₀ c₀ D₀ U₀)

theorem test_germ (η : S₁ p) (j : A.Index) {x : E} (hx : x ∈ (A.chart j).target) :
    ∃ ξ : Tests (ℝ × E) Fib p (cylinder ⊤),
      ∀ᶠ y in 𝓝 x,∀ t : ℝ,coordinate D₀ η.val.val j (t,y)=ξ (t,y) := by
  obtain ⟨K,hK,hU,hη⟩ := η.property
  obtain ⟨a,ha,ha'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((A.chart j).open_target.mem_nhds hx)
  let b : ContDiffBump x := ⟨a/2,a,half_pos ha,half_lt_self ha⟩
  let f := coordinate D₀ η.val.val j
  let g (z : ℝ × E) := b z.2 • f z
  have hf : ContDiff ℝ ∞ g := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z.2 ∈ Metric.closedBall x a
    · have hz' := (chart_target c hc A j z).mpr (ha' hz)
      exact ((b.contDiff.comp contDiff_snd).contDiffAt.smul
        ((η.val.property j).contDiffAt (((D₀).chart j).open_target.mem_nhds hz')))
    · apply (contDiffAt_const (c:=(0 : (ℝ × E) [⋀^Fin p]→L[ℝ] Fib))).congr_of_eventuallyEq
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
        (Metric.isClosed_closedBall.isOpen_compl.mem_nhds hz)] with w hw
      have hb : b w.2=0 := by
        by_contra hn
        apply hw
        have h : w.2 ∈ support b := hn
        rw [b.support_eq] at h
        exact Metric.ball_subset_closedBall h
      exact show b w.2 • f w=0 by rw [hb,zero_smul]
  have hC := (hK.image continuous_fst).prod (isCompact_closedBall x a)
  have hs : tsupport g ⊆ (Prod.fst '' K) ×ˢ Metric.closedBall x a := by
    apply closure_minimal _ hC.isClosed
    rintro ⟨t,y⟩ h
    have hb : b y ≠ 0 := by
      intro he
      exact h (show b y • f (t,y)=0 by rw [he,zero_smul])
    have hy : y ∈ Metric.closedBall x a := by
      have h' : y ∈ support b := hb
      rw [b.support_eq] at h'
      exact Metric.ball_subset_closedBall h'
    refine ⟨⟨(t,(A.chart j).symm y),?_,rfl⟩,hy⟩
    by_contra hn
    have hz : rawCylinder c hc η.val.val (t,(A.chart j).symm y)=0 := hη _ hn
    have he := total_coordinate c hc A (rawCylinder c hc η.val.val) j t (ha' hy)
    rw [hz,map_zero] at he
    apply h
    change b y • f (t,y)=0
    rw [show f (t,y)=0 from he,smul_zero]
  refine ⟨⟨g,hf,hC.of_isClosed_subset (isClosed_tsupport _) hs,?_⟩,?_⟩
  · intro z hz
    obtain ⟨w,hw,he⟩ := (hs hz).1
    exact ⟨he ▸ (hU hw).1,mem_univ _⟩
  · filter_upwards [b.eventuallyEq_one] with y hy
    intro t
    change f (t,y)=b y • f (t,y)
    rw [hy,Pi.one_apply,one_smul]


omit [FiniteDimensional ℝ E] in
theorem strip_germ {f g : ℝ × E → (ℝ × E) [⋀^Fin p]→L[ℝ] Fib}
    {x : E} (he : ∀ᶠ y in 𝓝 x,∀ t : ℝ,f (t,y)=g (t,y)) (t : ℝ) :
    f =ᶠ[𝓝 (t,x)] g := by
  filter_upwards [(continuous_snd.tendsto (t,x)).eventually he] with z hz
  exact hz z.1

variable [T2Space M]

theorem compactD_chart (V : Set M) (α : supported c hc A V p) (j : A.Index)
    {x : E} (hx : x ∈ (A.chart j).target) :
    coordinate A (compactD c hc A V p α).val.val j x=extDeriv (coordinate A α.val.val j) x :=
  flat_d_chart c hc A α.val j hx

theorem derivative_germ (η : S₁ p) (j : A.Index)
    {x : E} (hx : x ∈ (A.chart j).target) {ξ : Tests (ℝ × E) Fib p (cylinder ⊤)}
    (he : ∀ᶠ y in 𝓝 x,∀ t : ℝ,coordinate D₀ η.val.val j (t,y)=ξ (t,y)) :
    ∀ᶠ y in 𝓝 x,∀ t : ℝ,coordinate D₀ (d₁ p η).val.val j (t,y)=
      testD (ℝ × E) Fib p (cylinder ⊤) ξ (t,y) := by
  filter_upwards [(A.chart j).open_target.mem_nhds hx,eventually_eventually_nhds.mpr he] with y hy h
  intro t
  rw [compactD_chart C₀ c₀ D₀ U₀ η j ((chart_target c hc A j (t,y)).mpr hy),testD_apply]
  exact (strip_germ (g:=(ξ : ℝ × E → _)) h t).extDeriv_eq

end ANNS.FlatCylinder
