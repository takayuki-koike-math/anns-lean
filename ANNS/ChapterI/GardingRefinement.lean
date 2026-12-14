module

public import ANNS.ChapterI.GardingIntrinsic

/-! # Subordinate square partition for the strongly elliptic system with its metric included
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

open scoped Bundle
variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    {B : M → Type*} [∀ x,NormedAddCommGroup (B x)] [∀ x,NormedSpace ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    (P : SquareSmoothPartition (E := Fin n → ℝ) (fun j ↦ (C.chart j).source))
    (g : HermitianMetric.ContinuousMetric (Fin r → ℂ) B)

    {m : ℕ} (Q : C.DifferentialOperator (2*m))

variable [T2Space M] [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M]

theorem garding_chart_window (hm : 0 < m) (h : C.PositivePrincipal g Q)
    (hg : C.SmoothHermitian g) (ρ : C.PositiveChartDensity) (hρ : C.SmoothDensity ρ)
    (j : C.Index) (y : (C.chart j).target) :
    ∃ W : Set (Fin n → ℝ), IsOpen W ∧ y.val ∈ W ∧ ∃ D : ℝ, 0 < D ∧
      ∀ K ⊆ W, HasGardingBound (C.energyCoefficients g Q ρ j) K D := by
  apply garding_neighborhood hm (C.strongAt_chart g Q h ρ j y.property)
  intro a z
  exact (C.energyCoefficients_smooth g Q hg hρ j ⟨Fin.last (2*m),z.1⟩ a z.2).continuousOn.continuousAt
    ((C.chart j).open_target.mem_nhds y.property)

variable [CompactSpace M]

theorem garding_partition_open (hm : 0 < m) (h : C.PositivePrincipal g Q)
    (hg : C.SmoothHermitian g) (ρ : C.PositiveChartDensity) (hρ : C.SmoothDensity ρ) :
    ∃ R : SquareSmoothPartition (E := Fin n → ℝ) (fun j ↦ (C.chart j).source),
      ∀ i : R.Index, ∃ j : P.Index, R.chart i = P.chart j ∧
        tsupport (R.weight i) ⊆ support (P.weight j) ∧
        ∃ W : Set (Fin n → ℝ), IsOpen W ∧ C.sobolevCarrier R i ⊆ W ∧
          ∃ D : ℝ, 0 < D ∧ ∀ K ⊆ W, HasGardingBound (C.energyCoefficients g Q ρ (R.chart i)) K D := by
  classical
  let I := Σ j : P.Index,(C.chart (P.chart j)).target
  choose W ho hx hD using fun z : I ↦ C.garding_chart_window g Q hm h hg ρ hρ (P.chart z.1) z.2
  let V := fun z : I ↦ support (P.weight z.1) ∩ ((C.chart (P.chart z.1)).source ∩
    (C.chart (P.chart z.1)) ⁻¹' W z)
  have hv (z : I) : IsOpen (V z) :=
    (isOpen_ne_fun (P.weight z.1).property.continuous continuous_const).inter
      ((C.chart (P.chart z.1)).isOpen_inter_preimage (ho z))
  have hc (x : M) : ∃ z : I,x ∈ V z := by
    have hne : ∃ j : P.Index, P.weight j x ≠ 0 := by
      by_contra! hz
      have hh := P.sum_sq x
      simp [hz] at hh
    obtain ⟨j,hj⟩ := hne
    have hs := P.subordinate j (subset_tsupport _ (show x ∈ support (P.weight j) from hj))
    let z : I := ⟨j,⟨_,(C.chart (P.chart j)).map_source hs⟩⟩
    exact ⟨z,hj,hs,hx z⟩
  obtain ⟨S⟩ := SquareSmoothPartition.exists_of_open_cover (E := Fin n → ℝ) V hv hc
  let R : SquareSmoothPartition (E := Fin n → ℝ) (fun j ↦ (C.chart j).source) :=
    { Index := S.Index
      finite := S.finite
      chart := fun i ↦ P.chart (S.chart i).1
      weight := S.weight
      nonneg := S.nonneg
      compact := S.compact
      subordinate := fun i _ hy ↦ (S.subordinate i hy).2.1
      sum_sq := S.sum_sq }
  refine ⟨R,fun i ↦ ?_⟩
  obtain ⟨D,hpos,hb⟩ := hD (S.chart i)
  refine ⟨(S.chart i).1,rfl,fun _ hy ↦ (S.subordinate i hy).1,
    W (S.chart i),ho _,?_,D,hpos,hb⟩
  rintro _ ⟨x,hy,rfl⟩
  exact (S.subordinate i hy).2.2

theorem garding_partition (hm : 0 < m) (h : C.PositivePrincipal g Q)
    (hg : C.SmoothHermitian g) (ρ : C.PositiveChartDensity) (hρ : C.SmoothDensity ρ) :
    ∃ R : SquareSmoothPartition (E := Fin n → ℝ) (fun j ↦ (C.chart j).source),
      ∀ i : R.Index, ∃ j : P.Index, R.chart i = P.chart j ∧
        tsupport (R.weight i) ⊆ support (P.weight j) ∧
        ∃ D : ℝ, 0 < D ∧ HasGardingBound (C.energyCoefficients g Q ρ (R.chart i)) (C.sobolevCarrier R i) D := by
  obtain ⟨R,hR⟩ := C.garding_partition_open P g Q hm h hg ρ hρ
  refine ⟨R,fun i ↦ ?_⟩
  obtain ⟨j,he,hs,W,_,hw,D,hD,hb⟩ := hR i
  exact ⟨j,he,hs,D,hD,hb _ hw⟩

end ANNS.SmoothBundle.CoordinateCover
