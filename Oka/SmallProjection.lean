module

public import Oka.Reduced

/-! Finite projections of germs with a single central point. Composition with a monic projection. -/

@[expose] public section
noncomputable section
open Set Filter Polynomial
open scoped Topology ContDiff Classical
namespace Oka.Third
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
open Second FiniteMap
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
variable {Z S T : Set V} {a : V} {π : V → B} {f g : V → ℂ}
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
open Weak

/-- Only the set-theoretic finiteness and neighbourhood part of a finite map. -/
structure ClosedFibre (π : V → B) (Z : Set V) (p : B) : Prop where
  finite : (Points π Z p).Finite
  closed : ∀ {F : V → Prop}, (∀ z ∈ Points π Z p, ∀ᶠ w in 𝓝 z, F w) →
    ∀ᶠ x in 𝓝 p, ∀ z ∈ Points π Z x, F z

structure Small (π : V → B) (Z : Set V) (a : V) : Prop where
  center : π a = 0
  point : a ∈ Z
  space : AnalyticSetAt Z a
  hol : AnalyticAt ℂ π a
  small : Concentrated π Z 0 a
  fibres : ∀ᶠ x in 𝓝 (0 : B), ClosedFibre π Z x

theorem Small.finiteAt [FiniteDimensional ℂ B] (h : Small π Z a) :
    ∀ᶠ x in 𝓝 (0 : B), FiniteAt π Z x := by
  filter_upwards [h.fibres,h.small (analytic_near h.space),h.small h.hol.eventually_analyticAt]
    with x hx hz ha using ⟨hx.finite,hx.closed,hz,ha⟩

theorem analytic_away (h : AnalyticSetAt Z a) (ha : a ∉ Z) :
    ∀ᶠ z in 𝓝 a, z ∉ Z := by
  obtain ⟨n,F,hF,he⟩ := h
  obtain ⟨i,hi⟩ := not_forall.mp (mt he.self_of_nhds.mpr ha)
  filter_upwards [he,(hF i).continuousAt.eventually_ne hi] with z hz hne h' using hne (hz.mp h' i)

theorem small_start (h : AnalyticSetAt Z a) (ha : a ∈ Z) : Small (fun z => z-a) Z a := by
  have ht (x : V) : Tendsto (fun y => y+a) (𝓝 x) (𝓝 (x+a)) :=
    (continuous_id.add continuous_const).tendsto x
  have ht0 : Tendsto (fun y => y+a) (𝓝 0) (𝓝 a) := by simpa using ht 0
  refine ⟨sub_self _,ha,h,analyticAt_id.sub analyticAt_const,?_,?_⟩
  · intro F hF
    filter_upwards [ht0.eventually hF] with x hx z hz
    have e : z - a = x := hz.2
    rwa [← e,sub_add_cancel] at hx
  · filter_upwards [ht0.eventually (analytic_near h)] with x hx
    refine ⟨(finite_singleton (x+a)).subset ?_,?_⟩
    · exact fun _ hz => sub_eq_iff_eq_add.mp hz.2
    intro F hF
    have he : ∀ᶠ z in 𝓝 (x+a), z ∈ Z → F z := by
      by_cases hz : x+a ∈ Z
      · exact (hF _ ⟨hz,add_sub_cancel_right _ _⟩).mono (fun _ h' _ => h')
      · exact (analytic_away hx hz).mono (fun _ h' hz' => (h' hz').elim)
    filter_upwards [(ht x).eventually he] with y hy z hz
    rw [← show z-a = y from hz.2,sub_add_cancel] at hy
    exact hy hz.1

theorem Small.rotate (h : Small π Z a) (L : W ≃L[ℂ] B) :
    Small (L.symm ∘ π) Z a := by
  have ht : Tendsto L (𝓝 0) (𝓝 0) := by simpa using L.continuous.tendsto 0
  have he (x : W) : Points (L.symm ∘ π) Z x = Points π Z (L x) := by
    ext z
    simp only [Points,mem_ofPred_eq,Function.comp_apply,L.symm_apply_eq]
  refine ⟨by simp [h.center],h.point,h.space,(L.symm.analyticAt _).comp h.hol,?_,?_⟩
  · intro F hF
    filter_upwards [ht.eventually (h.small hF)] with x hx
    rwa [he]
  · filter_upwards [ht.eventually h.fibres] with x hx
    refine ⟨by rw [he]; exact hx.finite,?_⟩
    intro F hF
    rw [he] at hF
    filter_upwards [(L.continuous.tendsto x).eventually (hx.closed hF)] with y hy
    rwa [he]

variable {n : ℕ} {c : Fin (n+1) → B → ℂ} {ρ : V → B × ℂ}

omit [NormedSpace ℂ V] in
theorem closed_step {x : B} (ht : ∀ x, c (Fin.last n) x = 1)
    (hc : ∀ i, AnalyticAt ℂ (c i) x)
    (hf : ∀ y, polynomialFamily c (x,y) = 0 → ClosedFibre ρ Z (x,y)) :
    ClosedFibre (Prod.fst ∘ ρ) (Z ∩ ρ ⁻¹' hypersurface c) x := by
  refine ⟨((finite_roots ht x).biUnion (fun y hy => (hf y hy).finite)).subset ?_,?_⟩
  · intro z hz
    have he : (ρ z).1 = x := hz.2
    subst x
    exact mem_iUnion₂.mpr ⟨(ρ z).2,hz.1.2,hz.1.1,rfl⟩
  intro F hF
  have he := all_roots_near hc ht (B := fun w => ∀ z ∈ Points ρ Z w, F z) (by
    intro y hy
    exact (hf y hy).closed (fun z hz => hF z
      ⟨⟨hz.1,show ρ z ∈ hypersurface c by rw [hz.2]; exact hy⟩,congrArg Prod.fst hz.2⟩))
  filter_upwards [he] with u hu z hz
  have e : (ρ z).1 = u := hz.2
  subst u
  exact hu _ hz.1.2 z ⟨hz.1.1,rfl⟩

theorem Small.step (h : Small ρ Z a) (ht : ∀ x, c (Fin.last n) x = 1)
    (hc : ∀ i, AnalyticAt ℂ (c i) 0)
    (h0 : ∀ y, polynomialFamily c (0,y) = 0 → y = 0)
    (he : ∀ᶠ z in 𝓝 a, z ∈ Z → ρ z ∈ hypersurface c) :
    Small (Prod.fst ∘ ρ) (Z ∩ ρ ⁻¹' hypersurface c) a := by
  refine ⟨by simp [h.center],⟨h.point,he.self_of_nhds h.point⟩,
    analytic_congr h.space (he.mono fun _ hz => ⟨fun h' => ⟨h',hz h'⟩,And.left⟩),
    analyticAt_fst.comp h.hol,?_,?_⟩
  · intro F hF
    have hu := all_roots_near hc ht (B := fun w => ∀ z ∈ Points ρ Z w, F z) (by
      intro y hy
      rw [h0 y hy]
      exact h.small hF)
    filter_upwards [hu] with u hu' z hz
    have e : (ρ z).1 = u := hz.2
    subst u
    exact hu' _ hz.1.2 z ⟨hz.1.1,rfl⟩
  · have hu := all_roots_near hc ht (B := ClosedFibre ρ Z) (by
      intro y hy
      rw [h0 y hy]
      exact h.fibres)
    filter_upwards [hu,Filter.eventually_all.mpr (fun i => (hc i).eventually_analyticAt)]
      with x hx ha using closed_step ht ha hx

end Oka.Third
