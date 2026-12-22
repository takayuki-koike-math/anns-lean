module

public import ANNS.ChapterIII.RegularFiberInterpolation

/-! # ANNS III.2.96. A uniform local bound from the analytic sections of a finite map. -/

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

def Few (S : Set X) (k : ℕ) : Prop := S.Finite ∧ S.ncard ≤ k

theorem Few.of_injective (ht : Few T k) {g : X → Y} (hg : MapsTo g S T)
    (hi : InjOn g S) : Few S k :=
  ⟨ht.1.of_injOn hg hi,(ncard_le_ncard_of_injOn _ hg hi ht.1).trans ht.2⟩

theorem Few.mono (h : Few S k) {R : Set X} (hi : R ⊆ S) : Few R k :=
  h.of_injective (g := id) (fun _ hz => hi hz) injective_id.injOn

theorem few_of_finite_subsets (h : ∀ R ⊆ S, R.Finite → R.ncard ≤ k) : Few S k := by
  by_cases hs : S.Finite
  · exact ⟨hs,h _ Subset.rfl hs⟩
  obtain ⟨R,hi,hf,he⟩ := Set.Infinite.exists_subset_ncard_eq hs (k+1)
  have := h _ hi hf
  omega

theorem generator_bound {G : Fin k → E → ℂ} (hg : GeneratesAt π D b G) :
    ∀ᶠ y in 𝓝 b, Few (Points π D y) k := by
  filter_upwards [hg] with y hy
  apply few_of_finite_subsets
  intro R hi hR
  let := hR.fintype
  rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
  apply point_bound (a := fun z : R => z.val) (G := G) Subtype.val_injective
  intro f hf
  obtain ⟨c,_,hc⟩ := hy f (fun z _ => ⟨f,hf z,Eventually.of_forall (fun _ _ => rfl)⟩)
  refine ⟨fun i => c i y,fun z => ?_⟩
  have hz := hi z.property
  simpa only [hz.2] using (hc z.val hz).self_of_nhds hz.1

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]

theorem fiber_bound (hc : Concentrated π D (π a) a)
    (hd : AnalyticSetAt D a) (hf : AnalyticAt ℂ π a) :
    ∃ k, ∀ᶠ y in 𝓝 (π a), Few (Points π D y) k := by
  obtain ⟨k,G,_,hg⟩ := local_sections hc rfl hd hf
  exact ⟨k,generator_bound hg⟩

end ANNS.ChapterIII.RegularIntegration

