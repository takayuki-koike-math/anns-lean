module

public import ANNS.ChapterI.FlatAlongComposition
public import ANNS.ChapterI.FlatMapEquivalence

/-! # I.8.42. Functoriality including the induced inverse transport on the coefficient bundle. -/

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


variable {Y τ R : Type*} [TopologicalSpace Y] {e : Cocycle τ Y G} {g : Y → N}
    [NormedAddCommGroup R] [NormedSpace ℝ R] [FiniteDimensional ℝ R] [ChartedSpace R Y]
    [IsManifold 𝓘(ℝ,R) ∞ Y] (Q : Along d e g) (he : e.IsFlat)
    (B : SmoothBundle.AdaptedCenters (E:=R) (Fin r → ℂ) (e.NativeFiber (F:=Fin r → ℂ) he))
    (hf : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ f)
    (hg : ContMDiff 𝓘(ℝ,R) 𝓘(ℝ,F) ∞ g)

theorem pull_comp (α : Open.Space A ⊤ p) :
    Q.pull hd he D B hg (U:=⊤) (V:=⊤) (fun _ _ ↦ trivial) p
      (P.pull hc hd A D hf (fun _ _ ↦ trivial) p α) =
      (P.comp Q hg.continuous).pull hc he A B (hf.comp hg) (fun _ _ ↦ trivial) p α := by
  apply Open.ext B
  intro y hy
  apply ContinuousAlternatingMap.ext
  intro v
  rw [Q.pull_eval _ _ _ _ _ _ _ hy,P.pull_eval _ _ _ _ _ _ _ (show g y ∈ (⊤ : Opens N) from trivial),
    pull_eval _ _ _ _ _ _ _ _ hy]
  change Q.val y • (P.val (g y) • (show Fib from α.val (f (g y))
      (mfderiv I₀ J f (g y) ∘ mfderiv 𝓘(ℝ,R) I₀ g y ∘ v))) =
    (Q.val y * P.val (g y)) • (show Fib from α.val ((f ∘ g) y) (mfderiv 𝓘(ℝ,R) J (f ∘ g) y ∘ v))
  rw [mul_smul,mfderiv_comp y (hf.mdifferentiable (by simp) _) (hg.mdifferentiable (by simp) _)]
  rfl

theorem onTop_comp (p : ℕ) :
    (Q.onTop hd he D B hg p).comp (P.onTop hc hd A D hf p)=
      (P.comp Q hg.continuous).onTop hc he A B (hf.comp hg) p := by
  apply LinearMap.ext
  intro x
  refine Quotient.inductionOn x (fun α ↦ ?_)
  change Submodule.Quotient.mk _=Submodule.Quotient.mk _
  congr 1
  apply Subtype.ext
  exact P.pull_comp hc hd A D Q he B hf hg α.val

theorem factor_through_bundle
    (B' : SmoothBundle.AdaptedCenters (E:=F) Fib
      ((c.pullback ⟨f,hf.continuous⟩).NativeFiber (F:=Fib) (c.pullback_isFlat _ hc))) (p : ℕ) :
    ((P.onBundle hf.continuous).onTop (c.pullback_isFlat _ hc) hd B' D contMDiff_id p).comp
      ((canonical c hc ⟨f,hf.continuous⟩).onTop hc (c.pullback_isFlat _ hc) A B' hf p)=
      P.onTop hc hd A D hf p := by
  rw [onTop_comp]
  have h : ((canonical c hc ⟨f,hf.continuous⟩).comp
      (P.onBundle hf.continuous) continuous_id : Along c d f)=P := by
    cases P
    simp [comp,onBundle,canonical,Function.comp_def]
  exact congrArg (fun L : Along c d f ↦ L.onTop hc hd A D hf p) h

end Along

end ANNS.FlatMaps
