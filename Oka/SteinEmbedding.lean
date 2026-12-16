module

public import Oka.LocalImmersion
public import Oka.ProperCoordinates

/-! Finite-dimensional Stein embedding by global functions. A proper tuple is enlarged
by functions that are simultaneously injective and locally give analytic coordinates.
The dimension bound here is not intended to be optimal. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Stein
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
open AnalyticSheaf Transfer Cartan
variable {X : Type} [TopologicalSpace X]
variable {U W T : Opens X} {I J L : Type} {p : X}
variable {A : Functions X}
variable {d : ℕ} {K B : Set X}
variable [Fintype I] [Fintype J]


omit [Fintype I] in
theorem proper_more {s : I → A.Global} {t : J → A.Global} (hs : IsProperMap (A.tuple s))
    (e : I → J) (h : ∀ i, t (e i) = s i) : IsProperMap (A.tuple t) := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨A.tuple_cont _,fun K hk => ?_⟩
  let P := project e
  have hc := hs.isCompact_preimage (hk.image P.continuous)
  apply hc.of_isClosed_subset (hk.isClosed.preimage (A.tuple_cont t))
  intro x hx
  exact ⟨A.tuple t x,hx,funext fun i => congrArg (fun f => A.val f x) (h i)⟩

theorem global_coordinates {s : I → A.Global} (he : Topology.IsEmbedding (A.tuple s))
    (hr : Ready s univ) : A.Coordinates s ⊤ := by
  have hinv (x : X) (P : X → Prop) (hp : ∀ᶠ y in 𝓝 x, P y) :
      ∀ᶠ z in 𝓝 (A.tuple s x), ∀ y, A.tuple s y = z → P y := by
    rwa [he.toIsInducing.nhds_eq_comap,eventually_comap] at hp
  refine ⟨he.injective.injOn,fun x _ P hp =>
    (hinv x P hp).mono (fun _ hz y _ => hz y),?_,?_⟩
  · intro W _ p hp
    obtain ⟨U,hu,hU⟩ := hr.2 p trivial
    obtain ⟨n,g,hg,he⟩ := hU.image (W ⊓ U) inf_le_right p ⟨hp,hu⟩
    refine ⟨n,g,hg,?_⟩
    filter_upwards [hinv p (fun y => y ∈ U) (U.isOpen.mem_nhds hu),he] with z hz h
    exact Iff.trans ⟨by rintro ⟨x,hx,rfl⟩; exact ⟨x,⟨hx,hz _ rfl⟩,rfl⟩,
      by rintro ⟨x,hx,rfl⟩; exact ⟨x,hx.1,rfl⟩⟩ h
  · intro p _
    obtain ⟨U,hu,hU⟩ := hr.2 p trivial
    exact hU.repr _ hu

/-- Closed holomorphic embedding into Euclidean space with a uniform bound on
the number d of global functions required as local coordinates. -/
theorem IsStein.embedding [T2Space X] [LocallyCompactSpace X] [SigmaCompactSpace X]
    (H : IsStein A) (D : LocalDimensionLE A d) :
    ∃ s : Fin (6*d+3) → A.Global, IsProperMap (A.tuple s) ∧
      Topology.IsClosedEmbedding (A.tuple s) ∧ A.Coordinates s ⊤ := by
  obtain ⟨f,hf⟩ := H.proper_map D
  obtain ⟨g,hg⟩ := Cover.ready (J := Fin (2*d+1)) H D (by simp)
  let L := (Fin 2 × Fin (2*d+1)) ⊕ Fin (2*d+1)
  let e : L ≃ Fin (6*d+3) := Fintype.equivOfCardEq (by
    simp [L,Fintype.card_sum,Fintype.card_prod]; omega)
  let s := (Sum.elim f g) ∘ e.symm
  have hs : IsProperMap (A.tuple s) := proper_more hf (fun i => e (.inl i))
    (fun i => by simp [s])
  have hr : Ready s univ := hg.more (fun i => e (.inr i)) (fun i => by simp [s])
  have he : Topology.IsClosedEmbedding (A.tuple s) :=
    .of_continuous_injective_isClosedMap (A.tuple_cont _) (fun _ _ h => hr.1 trivial trivial h)
      hs.isClosedMap
  exact ⟨s,hs,he,global_coordinates he.toIsEmbedding hr⟩

end Oka.Stein
