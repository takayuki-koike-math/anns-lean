module

public import Oka.SteinSubspaces
public import Oka.CartanFunctions

/-! Closed analytic subsets of holomorphically convex domains are Stein.
We also prove holomorphic extension on the original domain. -/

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


theorem Functions.hull_closed (A : Functions X) (K : Set X) : IsClosed (A.hull K) := by
  apply isOpen_compl_iff.mp
  rw [isOpen_iff_mem_nhds]
  intro x hx
  change ¬ ∀ (s : A.Global) (r : ℝ), (∀ y ∈ K, ‖A.val s y‖ ≤ r) → ‖A.val s x‖ ≤ r at hx
  push Not at hx
  obtain ⟨s,r,hb,he⟩ := hx
  filter_upwards [(isOpen_lt continuous_const (A.continuous s).norm).mem_nhds he]
    with y hy h using (h s r hb).not_gt hy

theorem IsStein.convex_of_closed {Y : Type} [TopologicalSpace Y] {B : Functions Y}
    (H : IsStein A) {f : Y → X} (hf : Topology.IsClosedEmbedding f)
    (pull : ∀ s : A.Global, ∃ b : B.Global, ∀ y, B.val b y = A.val s (f y)) :
    ∀ K, IsCompact K → IsCompact (B.hull K) := by
  intro K hk
  apply (hf.isCompact_preimage (H.convex _ (hk.image hf.continuous))).of_isClosed_subset
    (B.hull_closed K)
  intro y hy s r hr
  obtain ⟨b,hb⟩ := pull s
  rw [← hb]
  exact hy b r (fun z hz => by rw [hb]; exact hr (f z) (mem_image_of_mem _ hz))

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
variable {D : Opens V} {S : Set V} {f : V → ℂ}

omit [FiniteDimensional ℂ V] in
theorem analytic_closed (ha : ∀ p ∈ D, Second.AnalyticSetAt S p) :
    IsClosed {p : D | p.val ∈ S} := by
  apply isOpen_compl_iff.mp
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have ht : Tendsto (Subtype.val : D → V) (𝓝 x) (𝓝 x.val) :=
    continuous_subtypeVal.continuousAt
  exact ht.eventually (Third.analytic_away (ha _ x.property) hx)

theorem closed_subspace_stein (hd : HolomorphicallyConvex V D)
    (hs : S ⊆ D) (ha : ∀ p ∈ D, Second.AnalyticSetAt S p) :
    IsStein (subspace S) := by
  let f : S → D := fun y => ⟨y.val,hs y.property⟩
  have hf : Topology.IsClosedEmbedding f := by
    refine ⟨Topology.IsEmbedding.subtypeVal.of_comp_iff.mp
      Topology.IsEmbedding.subtypeVal,?_⟩
    have he : range f = {p : D | p.val ∈ S} := by
      ext p
      exact ⟨by rintro ⟨y,rfl⟩; exact y.property,fun h => ⟨⟨p,h⟩,rfl⟩⟩
    rw [he]
    exact analytic_closed ha
  have h := subspace_presentation (S := S) (fun x hx => ha x (hs hx))
  apply h.stein
  apply (domain_stein hd).convex_of_closed hf
  intro s
  have hg := functionOfSection_analytic D ⊤ (E := V) s
  rw [ambientOpen_top] at hg
  obtain ⟨b,hb⟩ := h.pull ⊤ (functionOfSection D ⊤ (E := V) s) (fun x _ => hg _ (hs x.property))
  exact ⟨b,fun y => (hb ⟨y,trivial⟩).trans (functionOfSection_value D ⊤ s ⟨f y,trivial⟩)⟩

theorem domain_extension_of_germs (hd : HolomorphicallyConvex V D) (hs : S ⊆ D)
    (ha : ∀ p ∈ D, Second.AnalyticSetAt S p) (hf : LocalRestriction S f) :
    ∃ F : V → ℂ, AnalyticOnNhd ℂ F D ∧ EqOn F f S := by
  let Z : Set D := {p | p.val ∈ S}
  have he : ambientSubset D Z = S := by
    ext x
    exact ⟨by rintro ⟨y,hy,rfl⟩; exact hy, fun h => ⟨⟨x,hs h⟩,h,rfl⟩⟩
  have hc : IsClosed Z := analytic_closed ha
  have hi := coherent_ideal_of_local_equations D Z (by
    rw [he]
    exact fun x => ha x x.property)
  rw [← he] at hf ⊢
  exact extension_of_vanishing hc (domain_theoremB hd hi Nat.one_pos) (localRestriction_iff.mp hf)

theorem domain_extend_regular (hd : HolomorphicallyConvex V D) (hs : S ⊆ D)
    (ha : ∀ p ∈ D, Second.AnalyticSetAt S p) {u : S → ℂ} (hu : RegularOn S u) :
    ∃ F : V → ℂ, AnalyticOnNhd ℂ F D ∧ ∀ p : S, F p = u p := by
  let f := fun x => if hx : x ∈ S then u ⟨x,hx⟩ else 0
  have he (p : S) : f p = u p := by simp [f,p.property]
  have hf : LocalRestriction S f := by
    intro p hp
    obtain ⟨g,hg,hg'⟩ := hu ⟨p,hp⟩
    rw [EventuallyEq,Topology.IsInducing.subtypeVal.nhds_eq_comap,eventually_comap] at hg'
    refine ⟨g,hg,?_⟩
    filter_upwards [hg'] with x hx h using (hx ⟨x,h⟩ rfl).trans (he ⟨x,h⟩).symm
  obtain ⟨F,hF,hF'⟩ := domain_extension_of_germs hd hs ha hf
  exact ⟨F,hF,fun p => (hF' p.property).trans (he p)⟩


end Oka.Stein
