module

public import Oka.NullEvaluation

/-! An ultrafilter converging to the origin that avoids every proper hypersurface germ, used to realize the zero ideal. -/

@[expose] public section
noncomputable section
namespace Oka.Nullstellensatz
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
open scoped Topology Classical ContDiff
open Set Filter Metric Polynomial HolGerm
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

def generic (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] : Filter V where
  sets := {s | ∃ (f : V → ℂ) (hf : AnalyticAt ℂ f 0), ofFun f hf ≠ 0 ∧
    ∀ᶠ z in 𝓝 0, f z ≠ 0 → z ∈ s}
  univ_sets := ⟨fun _ => 1,analyticAt_const,one_ne_zero,Eventually.of_forall (fun _ _ => trivial)⟩
  sets_of_superset := by
    rintro s t ⟨f,hf,ne,e⟩ h
    exact ⟨f,hf,ne,e.mono fun z hz hn => h (hz hn)⟩
  inter_sets := by
    rintro s t ⟨f,hf,ne,e⟩ ⟨g,hg,ng,d⟩
    refine ⟨fun z => f z * g z,hf.mul hg,mul_ne_zero ne ng,?_⟩
    filter_upwards [e,d] with z hz kz h
    exact ⟨hz (left_ne_zero_of_mul h),kz (right_ne_zero_of_mul h)⟩

theorem faithful_filter : (generic V).NeBot := by
  rw [Filter.neBot_iff]
  intro e
  have h : ∅ ∈ generic V := by rw [e]; exact mem_bot
  obtain ⟨f,hf,nf,t⟩ := h
  apply nf
  apply Subtype.ext
  exact Germ.coe_eq.mpr (t.mono fun z hz => Classical.byContradiction hz)

theorem generic_le : generic V ≤ 𝓝 0 := by
  intro s hs
  exact ⟨fun _ => 1,analyticAt_const,one_ne_zero,(eventually_mem_set.mpr hs).mono
    (fun _ hz _ => hz)⟩

theorem zero_prime : Realized (⊥ : Ideal (HolGerm V)) := by
  have := faithful_filter (V := V)
  obtain ⟨U,h⟩ := Ultrafilter.exists_le (generic V)
  have t : Tendsto id (U : Filter V) (𝓝 0) := tendsto_id.mono_left (h.trans generic_le)
  refine ⟨V,U,id,t,fun a => ?_⟩
  rw [Submodule.mem_bot]
  refine ⟨fun e => by rw [e,map_zero],fun e => ?_⟩
  by_contra ne
  have k : ∀ᶠ z in (U : Filter V), a.representative z ≠ 0 :=
    h (show {z | a.representative z ≠ 0} ∈ generic V from
      ⟨_,a.representative_analytic,fun ha => ne (Subtype.ext (a.representative_germ.symm.trans
       (congrArg Subtype.val ha))),Eventually.of_forall (fun _ hx => hx)⟩)
  rw [at_rep,coe_zero] at e
  exact (k.and e).exists.elim fun _ ⟨hne,he⟩ => hne he

theorem point [Subsingleton V] : All V := by
  intro P hp
  by_cases e : P = ⊥
  · rw [e]
    exact zero_prime
  obtain ⟨a,ha,hn⟩ := exists_nonzero e
  exfalso
  apply hp.ne_top
  apply P.eq_top_of_isUnit_mem ha
  apply isUnit_of_value_ne_zero
  intro hz
  have h0 : a.representative 0 = 0 := (congrArg Germ.value a.representative_germ).trans hz
  apply hn
  apply Subtype.ext
  rw [← a.representative_germ]
  exact Germ.coe_eq.mpr (Eventually.of_forall (fun z => by rw [Subsingleton.elim z 0]; exact h0))
end Oka.Nullstellensatz
