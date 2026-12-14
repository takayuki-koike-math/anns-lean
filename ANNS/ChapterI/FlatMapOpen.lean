module

public import ANNS.ChapterI.FlatMapSmooth

/-! # I.8.42. Complex-linear pullback on the native open complexes and restriction compatibility. -/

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

def pull (p : ℕ) : Open.Space A U p →ₗ[ℂ] Open.Space D V p where
  toFun α := Open.pack D V _ (P.smoothOn hc hd A D hf h α)
  map_add' α β := by
    apply Open.ext D
    intro y hy
    rw [Open.pack_apply _ _ _ _ hy]
    simp only [Submodule.coe_add,Pi.add_apply,Open.pack_apply _ _ _ _ hy]
    apply ContinuousAlternatingMap.ext
    intro v
    exact smul_add (P.val y) (show Fib from α.val (f y) (mfderiv I₀ J f y ∘ v))
      (show Fib from β.val (f y) (mfderiv I₀ J f y ∘ v))
  map_smul' t α := by
    apply Open.ext D
    intro y hy
    rw [Open.pack_apply _ _ _ _ hy]
    simp only [RingHom.id_apply,Submodule.coe_smul,Pi.smul_apply,Open.pack_apply _ _ _ _ hy]
    apply ContinuousAlternatingMap.ext
    intro v
    exact smul_comm (P.val y) t (show Fib from α.val (f y) (mfderiv I₀ J f y ∘ v))

theorem pull_apply (α : Open.Space A U p) {y} (hy : y ∈ V) :
    (P.pull hc hd A D hf h p α).val y=P.sectionMap hc hd α.val y :=
  Open.pack_apply D V _ (P.smoothOn hc hd A D hf h α) hy

theorem pull_eval (α : Open.Space A U p) {y} (hy : y ∈ V) (v : Fin p → TangentSpace I₀ y) :
    (P.pull hc hd A D hf h p α).val y v=
      P.val y • (show Fib from α.val (f y) (mfderiv I₀ J f y ∘ v)) := by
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

end Along

end ANNS.FlatMaps
