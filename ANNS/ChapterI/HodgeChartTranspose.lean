module

public import ANNS.ChapterI.HodgeLocalTranspose
public import ANNS.ChapterI.EllipticChartAdjunction

/-! # Formal transpose on one chart with either slot compactly supported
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

namespace ANNS.Hodge
open EllipticLocal CoordinatePDE SmoothFields SmoothPartials BundleConnection SmoothBundle.CoordinateCover

open scoped Bundle ComplexConjugate
variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M]
    {B : M → Type*} [∀ x,NormedAddCommGroup (B x)]
    [∀ x,NormedSpace ℝ (B x)] [∀ x,NormedSpace ℂ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)] [FiberBundle (Fin r → ℂ) B]
    [VectorBundle ℂ (Fin r → ℂ) B] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)]
    (A : SmoothBundle.AdaptedCenters (E := Fin n → ℝ) (Fin r → ℂ) B)
    {p q t m l : ℕ}

attribute [local instance] modelGroup modelReal modelComplex oneGroup oneReal oneComplex

attribute [local instance] altGroup

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,Fin n → ℝ) x)]
attribute [local instance] altNorm altComplex
variable [SigmaCompactSpace M]
    [IsContinuousRiemannianBundle (Fin n → ℝ) (fun x : M ↦ TangentSpace 𝓘(ℝ,Fin n → ℝ) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,Fin n → ℝ) ∞ (Fin n → ℝ)
      (fun x : M ↦ TangentSpace 𝓘(ℝ,Fin n → ℝ) x)]

variable {A} (G : Geometry A)
variable [T2Space M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
    (hμ : IsRiemannianVolume n μ)
variable (P : Operator A p q 1)

include hμ in
theorem chart_transpose (j : A.Index) (f : Forms A q) (s v : Forms A p)
    (h : (A.formCover (Fin q)).TestOn (A.chart j).source f ∨
      (A.formCover (Fin p)).TestOn (A.chart j).source v)
    (h' : (A.formCover (Fin p)).TestOn (A.chart j).source s ∨
      (A.formCover (Fin p)).TestOn (A.chart j).source v)
    (he : ∀ y ∈ (A.chart j).target,(A.formCover (Fin p)).coordinateValue v j y ≠ 0 →
      (A.formCover (Fin p)).coordinateValue s j y = transposeColumn G P f j y) :
    G.pair μ f (P.map v) = G.pair μ s v := by
  let C := A.formCover (Fin p)
  let D := A.formCover (Fin q)
  refine (D.paired_chart_right (G.metric q) hμ j f (P.map v) _
    (h.imp id (P.test)) (P.apply v j)).trans ?_
  refine Eq.trans ?_ (C.paired_chart_left (G.metric p) hμ j s v _ h' he).symm
  exact System.dagger_integral (P.smooth j) (A.chart j).open_target (G.weight p j) (G.weight q j)
    (D.coordinateValue_smooth f j) (C.coordinateValue_smooth v j)
    (h.imp (fun h ↦ h.coord) (fun h ↦ h.coord))

include hμ in
theorem germ_transpose (j : A.Index) (f : Forms A q) (s v : Forms A p)
    {U : Set M} (hu : U ⊆ (A.chart j).source)
    (he : (A.formCover (Fin p)).WithinChart j (transposeColumn G P f j) s U)
    (hv : (A.formCover (Fin p)).TestOn U v) :
    G.pair μ f (P.map v) = G.pair μ s v := by
  apply chart_transpose G hμ P j f s v (.inr (hv.mono hu)) (.inr (hv.mono hu))
  intro y hy hne
  have hx : (A.chart j).symm y ∈ U := by
    by_contra hn
    apply hne
    have hz := (A.formCover (Fin p)).coordinate_glue v j hy
    rw [hv.zero_outside hn,map_zero] at hz
    exact hz.symm
  have h' := he _ hx
  rwa [(A.chart j).right_inv hy] at h'

end ANNS.Hodge
