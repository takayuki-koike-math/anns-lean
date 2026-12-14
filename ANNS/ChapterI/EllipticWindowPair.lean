module

public import ANNS.ChapterI.EllipticWindowBounds
public import ANNS.ChapterI.EllipticGramIntegrals
public import ANNS.ChapterI.HodgeDagger
public import ANNS.ChapterI.EllipticLocalSection
public import ANNS.ChapterI.EllipticDefectRegularity

/-! # Invert the local metric density and identify section pairings on an open neighborhood
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.SmoothBundle.CoordinateCover
open ANNS.SmoothFields ANNS.SmoothPartials ANNS.EllipticLocal CoordinatePDE

variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    {B : M → Type*} [∀ x,NormedAddCommGroup (B x)] [∀ x,NormedSpace ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    (g : HermitianMetric.ContinuousMetric (Fin r → ℂ) B)
open scoped ComplexConjugate
variable [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)]
variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,Fin n → ℝ) x)]
variable [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M] [SigmaCompactSpace M]
    [IsContinuousRiemannianBundle (Fin n → ℝ) (fun x : M ↦ TangentSpace 𝓘(ℝ,Fin n → ℝ) x)]
variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M} (hμ : IsRiemannianVolume n μ)
variable [T2Space M]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,Fin n → ℝ) ∞ (Fin n → ℝ)
      (fun x : M ↦ TangentSpace 𝓘(ℝ,Fin n → ℝ) x)]
variable (L : C.compactSections →ₗ[ℂ] ℂ) {m : ℕ} (Q : C.DifferentialOperator m)

def LocalPair (U : Set M) (s : C.compatible) : Prop :=
  ∀ t : C.compactSections,C.TestOn U t.val → L t = C.paired g μ s t.val

variable (j : C.Index) {K : Set (Chart n)}

include hμ in
omit [T2Space M] in
theorem paired_inChart (hg : C.SmoothHermitian g) (hk : K ⊆ (C.chart j).target) (hK : IsCompact K)
    (s f : C.compatible) (h : C.InChart j K f) :
    C.paired g μ s f =
      ∑ a,testPair (C.frameComponent j (C.metricBlock g C.canonicalDensity j) s a)
        (fun y ↦ C.coordinateValue f j y a) := by
  have ht : C.TestOn (C.chart j).source f := C.testWindow_on j ⟨K,hK⟩ hk
    ⟨⟨f,_,hK.image_of_continuousOn ((C.chart j).continuousOn_symm.mono hk),h⟩,h⟩
  rw [C.paired_chart g hμ j _ _ (.inr ht)]
  refine Eq.trans ?_ (C.gram_integral j hk hK Subset.rfl
    (C.metricBlock_smooth g _ hg C.canonicalDensity_smooth j) s f h)
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  have hz : C.coordinateValue f j y = 0 :=
    funext fun a ↦ C.coordinate_inChart j h a y hy hk
  rw [hz,gramPair_zero]

omit [MeasurableSpace M] [BorelSpace M] in
theorem frame_lift (hg : C.SmoothHermitian g)
    (b : Fin r → Chart n → ℂ) (hb : ∀ a,ContDiff ℝ ∞ (b a))
    {x : M} (hx : x ∈ (C.chart j).source) :
    ∃ (s : C.compatible) (V : Set M),IsOpen V ∧ x ∈ V ∧ V ⊆ (C.chart j).source ∧
      ∀ p ∈ V,∀ a,C.frameComponent j (C.metricBlock g C.canonicalDensity j) s a
        (C.chart j p) = b a (C.chart j p) := by
  let D := C.metricBlock g C.canonicalDensity j
  let v := fun y a ↦ ∑ i,inverseEntry D a i y * b i y
  have hd : FrameWeight (C.chart j).target D :=
    ⟨C.metricBlock_smooth g _ hg C.canonicalDensity_smooth j,
      fun _ hy ↦ (C.metricBlock_positive g _ j hy).injective⟩
  have hv : ContDiffOn ℝ ∞ v (C.chart j).target := contDiffOn_pi.mpr fun a ↦
    ContDiffOn.sum fun i _ ↦ (hd.inverse_smooth (C.chart j).open_target a i).mul (hb i).contDiffOn
  obtain ⟨s,V,ho,hxv,hs,he⟩ := C.extend_germ j v hv hx
  refine ⟨s,V,ho,hxv,hs,?_⟩
  intro p hp a
  rw [frameComponent,he p hp]
  exact congrFun (Hodge.System.weight_unweight hd ((C.chart j).map_source (hs hp))
    (fun i ↦ b i (C.chart j p))) a

end ANNS.SmoothBundle.CoordinateCover
