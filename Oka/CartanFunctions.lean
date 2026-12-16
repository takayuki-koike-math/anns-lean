module

public import Oka.CartanB

/-! Extension criteria using only sets, equations, and analytic germs in the ambient vector space. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Cartan
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1650000
open AnalyticSheaf
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
variable {D : Opens V} {R : Axes V} {K A B : Set V} {U W : Opens D} {F : AbSheaf D}
variable {S : Set V} {f : V → ℂ} {ι J : Type} [Fintype ι] [Fintype J]
variable {c : ι → ℂ} {r : ι → ℝ}


/-- Ordinary holomorphic functions on the reduced subspace, stated without sheaves. -/
def LocalRestriction (S : Set V) (f : V → ℂ) : Prop :=
  ∀ p ∈ S, ∃ g : V → ℂ, AnalyticAt ℂ g p ∧ ∀ᶠ x in 𝓝 p, x ∈ S → g x = f x

theorem localRestriction_iff :
    LocalRestriction S f ↔ LocallyHolomorphicOnSubset V S f := by
  constructor
  · intro h x hx
    obtain ⟨g,hg,he⟩ := h x hx
    obtain ⟨U,hu,ho,hxU⟩ := mem_nhds_iff.mp (hg.eventually_analyticAt.and he)
    exact ⟨U,ho,hxU,g,(holomorphic_iff_analytic ho).mpr (fun _ hy => (hu hy).1),
      fun _ hy => (hu hy.2).2 hy.1⟩
  · intro h x hx
    obtain ⟨U,ho,hxU,g,hg,he⟩ := h x hx
    refine ⟨g,(holomorphic_iff_analytic ho).mp hg x hxU,?_⟩
    filter_upwards [ho.mem_nhds hxU] with y hy h using he ⟨h,hy⟩

/-- Local zero sets at all points of D ensure that S is relatively closed. -/
theorem extension_of_germs (E : Exhaustion R D) (hs : S ⊆ D)
    (ha : ∀ p ∈ D, Second.AnalyticSetAt S p) (hf : LocalRestriction S f) :
    ∃ F : V → ℂ, AnalyticOnNhd ℂ F D ∧ EqOn F f S := by
  let Z : Set D := {p | p.val ∈ S}
  have he : ambientSubset D Z = S := by
    ext x
    exact ⟨by rintro ⟨y,hy,rfl⟩; exact hy, fun h => ⟨⟨x,hs h⟩,h,rfl⟩⟩
  have hc : IsClosed Z := by
    apply isOpen_compl_iff.mp
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have ht : Tendsto (Subtype.val : D → V) (𝓝 x) (𝓝 x.val) :=
      continuous_subtypeVal.continuousAt
    exact ht.eventually (Third.analytic_away (ha _ x.property) hx)
  have hi := coherent_ideal_of_local_equations D Z (by
    rw [he]
    exact fun x => ha x x.property)
  rw [← he] at hf ⊢
  exact extension_of_vanishing hc (theoremB E hi Nat.one_pos) (localRestriction_iff.mp hf)

theorem extension_of_equations (E : Exhaustion R D) {g : J → V → ℂ}
    (hg : ∀ j, AnalyticOnNhd ℂ (g j) D)
    (hf : LocalRestriction {x | x ∈ D ∧ ∀ j, g j x = 0} f) :
    ∃ F : V → ℂ, AnalyticOnNhd ℂ F D ∧ EqOn F f {x | x ∈ D ∧ ∀ j, g j x = 0} := by
  refine extension_of_germs E (fun _ hx => hx.1) ?_ hf
  intro x hx
  let e := Fintype.equivFin J
  refine ⟨_,fun i => g (e.symm i),fun i => hg _ x hx,?_⟩
  filter_upwards [D.isOpen.mem_nhds hx] with y hy
  exact ⟨fun h i => h.2 _,fun h => ⟨hy,fun j => by simpa using h (e j)⟩⟩

theorem polydisc_extension_of_germs {S : Set (ι → ℂ)} {f : (ι → ℂ) → ℂ}
    (hs : S ⊆ polydisc c r) (ha : ∀ p ∈ polydisc c r, Second.AnalyticSetAt S p)
    (hf : LocalRestriction S f) :
    ∃ F : (ι → ℂ) → ℂ, AnalyticOnNhd ℂ F (polydisc c r) ∧ EqOn F f S :=
  extension_of_germs (polyExhaustion _ _ _) hs ha hf

theorem polydisc_extension_of_equations {g : J → (ι → ℂ) → ℂ} {f : (ι → ℂ) → ℂ}
    (hg : ∀ j, AnalyticOnNhd ℂ (g j) (polydisc c r))
    (hf : LocalRestriction {x | x ∈ polydisc c r ∧ ∀ j, g j x = 0} f) :
    ∃ F : (ι → ℂ) → ℂ, AnalyticOnNhd ℂ F (polydisc c r) ∧
      EqOn F f {x | x ∈ polydisc c r ∧ ∀ j, g j x = 0} :=
  extension_of_equations (polyExhaustion _ _ _) hg hf

theorem entire_extension_of_germs (ha : ∀ p, Second.AnalyticSetAt S p)
    (hf : LocalRestriction S f) :
    ∃ F : V → ℂ, AnalyticOnNhd ℂ F univ ∧ EqOn F f S :=
  extension_of_germs (wholeExhaustion (Module.finBasis ℂ V).equivFun.toContinuousLinearEquiv)
    (subset_univ _) (fun p _ => ha p) hf

/-- A function defined only on S admits ambient holomorphic representatives. -/
def RegularOn (S : Set V) (u : S → ℂ) : Prop :=
  ∀ p : S, ∃ g : V → ℂ, AnalyticAt ℂ g p.val ∧ (fun x : S => g x) =ᶠ[𝓝 p] u

theorem extend_regular (E : Exhaustion R D) (hs : S ⊆ D)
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
  obtain ⟨F,hF,hF'⟩ := extension_of_germs E hs ha hf
  exact ⟨F,hF,fun p => (hF' p.property).trans (he p)⟩

theorem polydisc_extend_regular {S : Set (ι → ℂ)} (hs : S ⊆ polydisc c r)
    (ha : ∀ p ∈ polydisc c r, Second.AnalyticSetAt S p) {u : S → ℂ} (hu : RegularOn S u) :
    ∃ F : (ι → ℂ) → ℂ, AnalyticOnNhd ℂ F (polydisc c r) ∧ ∀ p : S, F p = u p :=
  extend_regular (polyExhaustion _ _ _) hs ha hu

/-- Arbitrary values can be prescribed on a relatively closed discrete subset. -/
theorem interpolate (E : Exhaustion R D) (hs : S ⊆ D) (hc : IsClosed {p : D | p.val ∈ S})
    [DiscreteTopology S] (u : S → ℂ) :
    ∃ F : V → ℂ, AnalyticOnNhd ℂ F D ∧ ∀ p : S, F p = u p := by
  apply extend_regular E hs
  · intro p hp
    by_cases h : p ∈ S
    · let e := (Module.finBasis ℂ V).equivFun.toContinuousLinearEquiv
      have hn : ∀ᶠ x in 𝓝 (⟨p,h⟩ : S), x.val = p := by rw [nhds_discrete]; exact rfl
      rw [Topology.IsInducing.subtypeVal.nhds_eq_comap,eventually_comap] at hn
      refine ⟨_,coord e p,fun j => coord_hol _ _ _ _,?_⟩
      filter_upwards [hn] with x hx
      constructor
      · intro hxS j
        have he : x = p := hx ⟨x,hxS⟩ rfl
        simp [coord,he]
      · intro he
        have hz : e (x-p) = 0 := funext he
        rwa [sub_eq_zero.mp (e.injective (hz.trans (map_zero e).symm))]
    · have hn : ∀ᶠ x in 𝓝 (⟨p,hp⟩ : D), x.val ∉ S := hc.isOpen_compl.mem_nhds h
      rw [Topology.IsInducing.subtypeVal.nhds_eq_comap,eventually_comap] at hn
      refine ⟨1,fun _ _ => 1,fun _ => analyticAt_const,?_⟩
      filter_upwards [hn] with x hx
      exact ⟨fun hxS => (hx ⟨x,hs hxS⟩ rfl hxS).elim,fun he => (one_ne_zero (he 0)).elim⟩
  · intro p
    exact ⟨fun _ => u p,analyticAt_const,by rw [EventuallyEq,nhds_discrete]; exact rfl⟩

end Oka.Cartan
