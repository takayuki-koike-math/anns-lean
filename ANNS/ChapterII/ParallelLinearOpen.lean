module

public import ANNS.ChapterII.ParallelLinearSmooth

/-! # ANNS II.3.65, II.3.73, II.3.83. The map on local forms commutes with restriction and the flat connection. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.Rect.Hom

open Set Function Filter Topology CousinData CousinData.Cocycle
open scoped ContDiff Manifold
set_option synthInstance.maxSize 65536
variable {ι κ M N G H : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    {c : Cocycle ι M G} {d : Cocycle κ N H} {f : N → M}
    {r s : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [DistribMulAction H (Fin s → ℂ)] [SMulCommClass H ℂ (Fin s → ℂ)]

open Bundle BundleConnection.Primal ChartTangentMaps
variable [ContinuousSMul G (Fin r → ℂ)] [ContinuousSMul H (Fin s → ℂ)]
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [ChartedSpace E M] [ChartedSpace F N] [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N]
    (P : Hom c d f r s) (hc : c.IsFlat) (hd : d.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (D : SmoothBundle.AdaptedCenters (E := F) (Fin s → ℂ) (d.NativeFiber (F := Fin s → ℂ) hd))
    {p : ℕ}

local notation "J" => 𝓘(ℝ,E)
local notation "I₀" => 𝓘(ℝ,F)
local notation "Fib" => (Fin r → ℂ)
local notation "Fout" => (Fin s → ℂ)

variable (hf : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ f)
    {U : Opens M} {V : Opens N} (h : MapsTo f V U)

def pull (p : ℕ) : Open.Space A U p →ₗ[ℂ] Open.Space D V p where
  toFun α := Open.pack D V _ (P.smoothOn hc hd A D hf h α)
  map_add' α β := by
    apply Open.ext D
    intro y hy
    rw [Open.pack_apply _ _ _ _ hy]
    simp only [Submodule.coe_add,Pi.add_apply,Open.pack_apply _ _ _ _ hy]
    apply ContinuousAlternatingMap.ext
    intro v
    exact (P.val y).map_add (show Fib from α.val (f y) (mfderiv I₀ J f y ∘ v))
      (show Fib from β.val (f y) (mfderiv I₀ J f y ∘ v))
  map_smul' t α := by
    apply Open.ext D
    intro y hy
    rw [Open.pack_apply _ _ _ _ hy]
    simp only [RingHom.id_apply,Submodule.coe_smul,Pi.smul_apply,Open.pack_apply _ _ _ _ hy]
    apply ContinuousAlternatingMap.ext
    intro v
    exact (P.val y).map_smul t (show Fib from α.val (f y) (mfderiv I₀ J f y ∘ v))

theorem pull_apply (α : Open.Space A U p) {y} (hy : y ∈ V) :
    (P.pull hc hd A D hf h p α).val y=P.sectionMap hc hd α.val y :=
  Open.pack_apply D V _ (P.smoothOn hc hd A D hf h α) hy

theorem pull_eval (α : Open.Space A U p) {y} (hy : y ∈ V) (v : Fin p → TangentSpace I₀ y) :
    (P.pull hc hd A D hf h p α).val y v=
      P.val y (show Fib from α.val (f y) (mfderiv I₀ J f y ∘ v)) := by
  rw [P.pull_apply hc hd A D hf h α hy]
  rfl

theorem pull_restrict {U' : Opens M} {V' : Opens N} (h' : MapsTo f V' U')
    (i : U' ≤ U) (j : V' ≤ V) (α : Open.Space A U p) :
    Open.restriction D V' V j (P.pull hc hd A D hf h p α)=
      P.pull hc hd A D hf h' p (Open.restriction A U' U i α) := by
  apply Open.ext D
  intro y hy
  apply ContinuousAlternatingMap.ext
  intro v
  rw [Open.restriction_apply D _ _ _ _ hy,P.pull_eval hc hd A D hf h α (j hy),
    P.pull_eval hc hd A D hf h' _ hy,Open.restriction_apply A _ _ _ _ (h' hy)]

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
  let T := (P.factor hc hd A D i j y).toContinuousLinearMap
  rw [Open.coordinate_congr_at D _ _ j _ (P.pull_apply hc hd A D hf h _ hy.2),
    P.coord_map hc hd A D hf _ i j hy.1 hx]
  change _=coordinate D (Open.d D (d.nativePrimalConnection hd D) V p
    (P.pull hc hd A D hf h p α)).val j y
  rw [Open.d_coordinate D _ V _ j hy,d.nativePrimal_localD,h₀.extDeriv_eq,h₁.extDeriv_eq,
    Rect.extDeriv_action T _ h₂,
    FormPullback.pullback_extDeriv _ _ h₃ (map_chart_smooth hc hd A D hf i j hy.1 hx)]
  unfold FormPullback.pullback NativeOpenFlat.d
  rw [Open.d_coordinate A _ U α i hm,c.nativePrimal_localD]

end ANNS.ChapterII.LocalDeRham.Rect.Hom
