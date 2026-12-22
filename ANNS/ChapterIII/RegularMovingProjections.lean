module

public import ANNS.ChapterIII.RegularFiberWindow

/-! # ANNS III.2.96. Controlling nearby linear projections by a single analytic map. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2270000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.RegularIntegration

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5600
open ANNS.ChapterIII ANNS.OneVariable ComplexTangent ComplexGeometry
open Set Filter Function Metric
open scoped Topology ContDiff Classical
open Oka.Second Oka.FiniteMap
variable {n m p k : ℕ} {A B U V Z : Set (H n)} {x z : H n}
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
variable {X Y : Type} {S : Set X} {T : Set Y} {π : E → F} {D : Set E} {a : E} {b : F}

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] {L : E →L[ℂ] F}

def augmented (z : (E →L[ℂ] F) × E) := (z.1,z.1 z.2)

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
theorem augmented_analytic (w : (E →L[ℂ] F) × E) :
    AnalyticAt ℂ augmented w :=
  analyticAt_fst.prod ((ContinuousLinearMap.id ℂ (E →L[ℂ] F)).analyticAt_bilinear w)

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
theorem family_analytic (hd : AnalyticSetAt D a) :
    AnalyticSetAt (Prod.snd ⁻¹' D) (L,a) := by
  obtain ⟨m,f,hf,he⟩ := hd
  exact ⟨m,fun i => f i ∘ Prod.snd,fun i => (hf i).comp analyticAt_snd,
    (show Tendsto Prod.snd (𝓝 (L,a)) (𝓝 a) from continuousAt_snd).eventually he⟩

theorem moving_bound (hd : AnalyticSetAt D a)
    (hi : ∀ᶠ z in 𝓝 a, z ∈ D → L z = L a → z = a) :
    ∃ U ∈ 𝓝 a, ∃ k, ∀ᶠ M : E →L[ℂ] F in 𝓝 L, ∀ y, Few (Points M (D ∩ U) y) k := by
  have he : ∀ᶠ z in 𝓝 (L,a), z.2 ∈ D → augmented z = augmented (L,a) → z = (L,a) := by
    filter_upwards [continuousAt_snd.eventually hi] with z hz hD h
    rcases z with ⟨M,w⟩
    have hM : M = L := congrArg Prod.fst h
    subst M
    exact Prod.ext rfl (hz hD (congrArg Prod.snd h))
  obtain ⟨W,hW,k,hk⟩ := fiber_window (family_analytic (L := L) hd) (augmented_analytic _) he
  obtain ⟨V,hV,U,hU,hs⟩ := mem_nhds_prod_iff.mp hW
  refine ⟨U,hU,k,?_⟩
  filter_upwards [hV] with M hM y
  apply (hk (M,y)).of_injective (g := fun z => (M,z))
  · intro z hz
    exact ⟨⟨hz.1.1,hs ⟨hM,hz.1.2⟩⟩,Prod.ext rfl hz.2⟩
  exact (show Injective (fun z : E => (M,z)) from
    fun _ _ h => congrArg Prod.snd h).injOn

end ANNS.ChapterIII.RegularIntegration

