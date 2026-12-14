module

public import ANNS.ChapterI.FlatMapOpen

/-! # I.8.42. Naturality for the intrinsic exterior covariant derivatives. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold

namespace ANNS.FlatMaps

open CousinData
set_option synthInstance.maxHeartbeats 500000
set_option synthInstance.maxSize 65536
variable {ι κ M N G : Type*} [TopologicalSpace M] [TopologicalSpace N] [Group G] [TopologicalSpace G]
    {c : Cocycle ι M G} {d : Cocycle κ N G} {f : N → M}

open Bundle BundleConnection.Primal CousinData.Cocycle ChartTangentMaps
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [ChartedSpace E M] [ChartedSpace F N] [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (P : Along c d f) (hc : c.IsFlat) (hd : d.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (D : SmoothBundle.AdaptedCenters (E := F) (Fin r → ℂ) (d.NativeFiber (F := Fin r → ℂ) hd))
    {p : ℕ}

local notation "J" => 𝓘(ℝ,E)
local notation "I₀" => 𝓘(ℝ,F)
local notation "Fib" => (Fin r → ℂ)

namespace Along

variable (hf : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ f)
    {U : Opens M} {V : Opens N} (h : MapsTo f V U)

theorem pull_d (p : ℕ) (α : Open.Space A U p) :
    P.pull hc hd A D hf h (p+1) (NativeOpenFlat.d c hc A U p α)=
      NativeOpenFlat.d d hd D V p (P.pull hc hd A D hf h p α) := by
  apply Open.coordinate_ext D V
  intro j y hy
  obtain ⟨i,hx⟩ := A.modelCover.covers (f ((D.chart j).symm y))
  have hm : mapChart hc hd A D f i j y ∈ Open.domain A U i := by
    refine ⟨(A.chart i).map_source hx,?_⟩
    change (A.chart i).symm ((A.chart i) (f ((D.chart j).symm y))) ∈ U
    rw [(A.chart i).left_inv hx]
    exact h hy.2
  have h₀ := Open.coordinate_eventuallyEq D _ _ V j hy (fun z hz ↦
    P.pull_apply hc hd A D hf h α hz)
  have h₁ := P.formula_germ hc hd A D hf α.val i j hy.1 hx
  have h₂ := (pulled_smooth hc hd A D hf α i j hy.1 hx (h hy.2)).differentiableAt (by simp)
  have h₃ := ((α.property.1 i).contDiffAt ((Open.domain A U i).isOpen.mem_nhds hm)).differentiableAt
    (by simp)
  let T := (actionCLE (F:=Fib) (P.factor hc hd A D i j y)).toContinuousLinearMap
  rw [Open.coordinate_congr_at D _ _ j _ (P.pull_apply hc hd A D hf h _ hy.2),
    P.coord_map hc hd A D hf _ i j hy.1 hx]
  change _=coordinate D (Open.d D (d.nativePrimalConnection hd D) V p
    (P.pull hc hd A D hf h p α)).val j y
  rw [Open.d_coordinate D _ V _ j hy,d.nativePrimal_localD,h₀.extDeriv_eq,h₁.extDeriv_eq,
    ConnectionForms.extDeriv_const_coefficientAction T _ h₂,
    FormPullback.pullback_extDeriv _ _ h₃ (map_chart_smooth hc hd A D hf i j hy.1 hx)]
  unfold FormPullback.pullback NativeOpenFlat.d
  rw [Open.d_coordinate A _ U α i hm,c.nativePrimal_localD]

end Along

end ANNS.FlatMaps
