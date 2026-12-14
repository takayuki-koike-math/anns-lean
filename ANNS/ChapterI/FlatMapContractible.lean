module

public import ANNS.ChapterI.FlatInducedMap
public import ANNS.ChapterI.NativeRestrictionContractible

/-! # I.8.42. On contractible opens the comparison reduces to one value in degree zero. -/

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

open NativeOpenFlat NonnegativeCohomology

theorem injective_zero [PreconnectedSpace U] (x : V) :
    Injective (P.induced hc hd A D hf h 0) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a
  refine Quotient.inductionOn a ?_
  intro α ha
  have he : P.pull hc hd A D hf h 0 α.val=0 :=
    congrArg (fun z ↦ (zeroEquiv _ (d_square d hd D V) z).val) ha
  have hx : α.val.val (f x.val)=0 := by
    apply ContinuousAlternatingMap.ext
    intro v
    let w : Fin 0 → TangentSpace I₀ x.val := Fin.elim0
    have heq : mfderiv I₀ J f x.val ∘ w = v := funext fun i ↦ i.elim0
    have hm := P.pull_eval hc hd A D hf h α.val x.property w
    rw [he,heq] at hm
    have hq := congrArg (fun u : Fib ↦ (P.val x.val)⁻¹ • u) hm.symm
    change (P.val x.val)⁻¹ • (P.val x.val • (show Fib from α.val.val (f x.val) v))=(P.val x.val)⁻¹ • (0 : Fib) at hq
    rw [inv_smul_smul,smul_zero] at hq
    exact hq
  have h0 : α=0 := by
    apply Subtype.ext
    apply Open.ext A
    intro y hy
    exact Eq.mp ((parallel_zero_locallyConstant c hc A U α.val α.property).apply_eq_of_preconnectedSpace
      ⟨f x.val,h x.property⟩ ⟨y,hy⟩) hx
  change classOf _ (d_square c hc A U) 0 α=0
  rw [h0,map_zero]

theorem on_contractible [T2Space M] [SigmaCompactSpace M] [T2Space N] [SigmaCompactSpace N]
    [ContractibleSpace U] [ContractibleSpace V] (p : ℕ) :
    Bijective (P.induced hc hd A D hf h p) := by
  cases p with
  | zero =>
    let a := contractibleZeroEquiv c hc A U
    let b := contractibleZeroEquiv d hd D V
    let L := b.toLinearMap.comp ((P.induced hc hd A D hf h 0).comp a.symm.toLinearMap)
    have hi := P.injective_zero hc hd A D hf h (Classical.arbitrary V)
    have hL : Injective L := b.injective.comp (hi.comp a.symm.injective)
    refine ⟨hi,fun y ↦ ?_⟩
    obtain ⟨z,hz⟩ := (LinearMap.injective_iff_surjective.mp hL) (b y)
    exact ⟨a.symm z,b.injective hz⟩
  | succ p =>
    let := contractible_positive c hc A U p
    let := contractible_positive d hd D V p
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _,fun _ ↦ ⟨0,Subsingleton.elim _ _⟩⟩

theorem on_empty [IsEmpty U] [IsEmpty V] (p : ℕ) :
    Bijective (P.induced hc hd A D hf h p) := by
  let : Subsingleton (Open.Space A U p) :=
    ⟨fun _ _ ↦ Open.ext A (fun x hx ↦ isEmptyElim (⟨x,hx⟩ : U))⟩
  let : Subsingleton (Open.Space D V p) :=
    ⟨fun _ _ ↦ Open.ext D (fun x hx ↦ isEmptyElim (⟨x,hx⟩ : V))⟩
  exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _,fun _ ↦ ⟨0,Subsingleton.elim _ _⟩⟩

end Along

end ANNS.FlatMaps
