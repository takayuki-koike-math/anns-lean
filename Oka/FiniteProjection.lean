module

public import Oka.FiniteStep

/-! Projections with any finite number of vertical coordinates. -/

@[expose] public section
noncomputable section
open Set Filter Polynomial
open scoped Topology ContDiff Classical
namespace Oka.FiniteMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
open Second Metric HolGerm
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]

variable {U : Type} [NormedAddCommGroup U] [NormedSpace ℂ U] {π : V → B}

theorem Works.reindex (h : Works π) (e : U ≃L[ℂ] V) : Works (π ∘ e) := by
  have prep {T : Set U} (ha : AnalyticSetAt T 0) (hs : Shrinks (π ∘ e) T) :
      AnalyticSetAt (e '' T) 0 ∧ Shrinks π (e '' T) := by
    constructor
    · rw [show e '' T = e.symm ⁻¹' T from Equiv.image_eq_preimage_symm e.toEquiv T]
      exact AnalyticSetAt.pullback e.symm (e.symm.analyticAt _) (by simpa)
    · intro F hf
      have ht : Tendsto e (𝓝 0) (𝓝 0) := by simpa using e.continuous.tendsto 0
      filter_upwards [hs (ht.eventually hf)] with x hx
      rintro _ ⟨z,hz,rfl⟩ hz'
      exact hx z hz hz'
  refine ⟨by simp [h.zero], h.cont.comp e.continuous, ?_, ?_, ?_⟩
  · intro T ha hs
    obtain ⟨ha', hs'⟩ := prep ha hs
    have hi := h.image ha' hs'
    rw [Set.image_image] at hi
    exact hi
  · intro T ha hs
    obtain ⟨ha', hs'⟩ := prep ha hs
    obtain ⟨n,G,hG,hg⟩ := h.spans ha' hs'
    refine ⟨n, fun i z => G i (e z), fun i z => (hG i _).comp (e.analyticAt z), ?_⟩
    filter_upwards [hg] with x hx f hf
    have hf' : ∀ z ∈ e '' T, π z = x →
        AnalyticAt ℂ (fun w => f (e.symm z) (e.symm w)) z := by
      rintro _ ⟨z, hz, rfl⟩ hz'
      rw [e.symm_apply_apply]
      exact (hf z hz hz').comp_of_eq (e.symm.analyticAt _) (e.symm_apply_apply _)
    obtain ⟨c,hc,he⟩ := hx _ hf'
    refine ⟨c,hc,fun z hz hq => ?_⟩
    filter_upwards [(e.continuous.tendsto z).eventually (he _ ⟨z,hz,rfl⟩ hq)] with w hw hw'
    simpa only [e.symm_apply_apply, Function.comp_apply] using hw ⟨w,hw',rfl⟩
  · intro T ha hs J _ f hf
    obtain ⟨ha', hs'⟩ := prep ha hs
    apply (h.rel ha' hs' (fun i z => f i (e.symm z))
      (fun i => (hf i).comp_of_eq (e.symm.analyticAt _) (map_zero _))).congr
    intro x v
    simp only [Along, LinearTest, Set.forall_mem_image, e.symm_apply_apply, Function.comp_apply]

theorem works_id [FiniteDimensional ℂ B] : Works (id : B → B) := by
  refine ⟨rfl,continuous_id,?_,?_,?_⟩
  · intro Z hz _
    simpa
  · intro Z _ _
    refine ⟨1,fun _ _ => 1,fun _ _ => analyticAt_const, Eventually.of_forall ?_⟩
    intro q f hf
    by_cases h : q ∈ Z
    · refine ⟨fun _ => f q, fun _ => hf q h rfl, ?_⟩
      rintro z _ rfl
      simp
    · exact ⟨fun _ _ => 0, fun _ => analyticAt_const, fun z hz e => (h (e ▸ hz)).elim⟩
  · intro Z hz _ I _ f hf
    apply (Restricts.equation (okaII B Z 0 hz) f hf).congr
    intro x v
    exact ⟨fun hh z hz e => by change z = x at e; subst x; exact hh hz, fun hh hx => hh x hx rfl⟩

/-- The projection theorem at a single central point, including the zero-dimensional cases. -/
theorem works_fst [FiniteDimensional ℂ B] [FiniteDimensional ℂ V] :
    Works (Prod.fst : B × V → B) := by
  generalize hn : Module.finrank ℂ V = n
  induction n generalizing V with
  | zero =>
    have : Subsingleton V := Module.finrank_zero_iff.mp hn
    let : Unique V := uniqueOfSubsingleton 0
    exact works_id.reindex (ContinuousLinearEquiv.prodUnique ℂ B V)
  | succ n ih =>
    let L : V ≃L[ℂ] ((Fin n → ℂ) × ℂ) :=
      ContinuousLinearEquiv.ofFinrankEq (by simp [hn, Module.finrank_prod])
    let e := ((ContinuousLinearEquiv.refl ℂ B).prodCongr L).trans
      (ContinuousLinearEquiv.prodAssoc ℂ B (Fin n → ℂ) ℂ).symm
    exact (ih (V := Fin n → ℂ) (by simp)).step.reindex e

end Oka.FiniteMap
