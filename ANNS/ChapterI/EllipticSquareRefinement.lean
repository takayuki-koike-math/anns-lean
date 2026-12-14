module

public import ANNS.ChapterI.IntrinsicEllipticCharts
public import ANNS.ChapterI.SobolevNullCoordinates

/-! # Choosing a square partition subordinate to elliptic neighborhoods

For every new cutoff we retain a parent coordinate with a nonvanishing
old weight throughout its closed support. This makes both the local
principal estimate and division by the old weight available there.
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
open ANNS.SmoothFields ANNS.SmoothPartials ANNS.EllipticLocal

variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    (P : SquareSmoothPartition (E := Fin n → ℝ) (fun j ↦ (C.chart j).source))
    {m : ℕ} (Q : C.DifferentialOperator m)

variable [T2Space M] [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M]

theorem elliptic_chart_window (hm : 0 < m) (h : C.IsElliptic Q)
    (j : C.Index) (y : (C.chart j).target) :
    ∃ W : Set (Fin n → ℝ), IsOpen W ∧ y.val ∈ W ∧ ∃ D : ℝ, 0 < D ∧
      ∀ K ⊆ W, TopControlled (Q.coefficients j) K D := by
  apply principal_neighborhood hm (C.ellipticAt_chart Q h j y.property)
  intro a z
  exact (Q.smooth j ⟨Fin.last m,z.1⟩ a z.2).continuousOn.continuousAt
    ((C.chart j).open_target.mem_nhds y.property)

variable [CompactSpace M]

theorem elliptic_partition_open (hm : 0 < m) (h : C.IsElliptic Q) :
    ∃ R : SquareSmoothPartition (E := Fin n → ℝ) (fun j ↦ (C.chart j).source),
      ∀ i : R.Index, ∃ j : P.Index, R.chart i = P.chart j ∧
        tsupport (R.weight i) ⊆ support (P.weight j) ∧
        ∃ W : Set (Fin n → ℝ), IsOpen W ∧ C.sobolevCarrier R i ⊆ W ∧
          ∃ D : ℝ, 0 < D ∧ ∀ K ⊆ W, TopControlled (Q.coefficients (R.chart i)) K D := by
  classical
  let I := Σ j : P.Index,(C.chart (P.chart j)).target
  choose W ho hx hD using fun z : I ↦ C.elliptic_chart_window Q hm h (P.chart z.1) z.2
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

theorem elliptic_partition (hm : 0 < m) (h : C.IsElliptic Q) :
    ∃ R : SquareSmoothPartition (E := Fin n → ℝ) (fun j ↦ (C.chart j).source),
      ∀ i : R.Index, ∃ j : P.Index, R.chart i = P.chart j ∧
        tsupport (R.weight i) ⊆ support (P.weight j) ∧
        ∃ D : ℝ, 0 < D ∧ TopControlled (Q.coefficients (R.chart i)) (C.sobolevCarrier R i) D := by
  obtain ⟨R,hR⟩ := C.elliptic_partition_open P Q hm h
  refine ⟨R,fun i ↦ ?_⟩
  obtain ⟨j,he,hs,W,_,hw,D,hD,hb⟩ := hR i
  exact ⟨j,he,hs,D,hD,hb _ hw⟩

end ANNS.SmoothBundle.CoordinateCover
