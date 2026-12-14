module

public import ANNS.ChapterI.FlatInducedMap
public import ANNS.ChapterI.FlatMapSection

/-! # I.8.42. The actual inverse coefficient map along a section gives a left inverse on cohomology. -/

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
    {s : M → N} (hs : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ s) (he : RightInverse s f)
    {U : Opens M} {V : Opens N} (h : MapsTo f V U) (h' : MapsTo s U V)

theorem pull_left (α : Open.Space A U p) :
    (reverse P he hs.continuous).pull hd hc D A hs h' p (P.pull hc hd A D hf h p α)=α := by
  apply Open.ext A
  intro x hx
  apply ContinuousAlternatingMap.ext
  intro v
  rw [pull_eval _ hd hc D A hs h' _ hx,P.pull_eval hc hd A D hf h α (h' hx)]
  have hm : (mfderiv I₀ J f (s x)) ∘ (mfderiv J I₀ s x) ∘ v=v := by
    have h₀ := mfderiv_comp x (hf.mdifferentiable (by simp) _) (hs.mdifferentiable (by simp) _)
    rw [show f ∘ s=id from funext he,mfderiv_id] at h₀
    exact funext fun i ↦ (congrArg (fun L ↦ L (v i)) h₀).symm
  change (P.val (s x))⁻¹ • (P.val (s x) • (show Fib from α.val (f (s x))
    ((mfderiv I₀ J f (s x)) ∘ (mfderiv J I₀ s x) ∘ v)))=_
  erw [inv_smul_smul,hm,he x]

theorem induced_left (p : ℕ) : LeftInverse
    ((reverse P he hs.continuous).induced hd hc D A hs h' p)
    (P.induced hc hd A D hf h p) := by
  intro x
  refine Quotient.inductionOn x (fun α ↦ ?_)
  change Submodule.Quotient.mk _=Submodule.Quotient.mk _
  congr 1
  apply Subtype.ext
  exact P.pull_left hc hd A D hf hs he h h' α.val

end Along

end ANNS.FlatMaps
