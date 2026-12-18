module

public import Oka.NormalizeLocalClosure

/-! Analyticity of the closure after excising a principal locus, by decomposition of the germ. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Second FiniteMap Third HolGerm
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [NormedAddCommGroup W] [NormedSpace ℂ W]
variable {Z : Set V} {a : V} {d : V → ℂ} {I : Type} [Fintype I]

theorem empty_closure_germ {E : Set V} (h : ∀ᶠ z in 𝓝 a, z ∉ E) :
    AnalyticSetAt (closure E) a := by
  have t := closure_near (E := ∅) (F := E) (h.mono fun _ h => iff_of_false (fun e => e) h)
  rw [closure_empty] at t
  exact analytic_congr (analytic_empty _) t

variable [FiniteDimensional ℂ V]

theorem prime_excise (h : AnalyticSetAt Z a) (hd : AnalyticAt ℂ d a)
    (t : (ideal Z a).IsPrime) : AnalyticSetAt (closure {z | z ∈ Z ∧ d z ≠ 0}) a := by
  by_cases e : germAt d a hd ∈ ideal Z a
  · exact empty_closure_germ ((mem_ideal hd).mp e |>.mono fun _ h s => s.2 (h s.1))
  have den := dense_of_cancel h hd (fun _ k => (t.mem_or_mem k).resolve_left e)
  apply analytic_congr h
  filter_upwards [den,analytic_closure_near h] with z hz k
  exact ⟨fun r => mem_closure_iff_frequently.mpr (hz r),
    fun r => k (closure_mono (show {z | z ∈ Z ∧ d z ≠ 0} ⊆ Z from fun _ s => s.1) r)⟩

/-- Removing a principal analytic locus and taking ordinary closure is analytic as a germ. -/
theorem analytic_excise (h : AnalyticSetAt Z a) (hd : AnalyticAt ℂ d a) :
    AnalyticSetAt (closure {z | z ∈ Z ∧ d z ≠ 0}) a := by
  have hw : WellFounded ((· > ·) : Ideal (HolGerm V) → Ideal (HolGerm V) → Prop) :=
    IsNoetherian.wf (HolGerm.noetherian V)
  generalize he : ideal Z a = J
  induction J using hw.induction generalizing Z with
  | h J ih =>
    subst J
    by_cases ha : a ∈ Z
    · by_cases ht : (ideal Z a).IsPrime
      · exact prime_excise h hd ht
      obtain ⟨B,C,hB,hC,eB,eC,t⟩ := split_nonprime h ha ht
      have r := image_union (ih _ eB hB rfl) (ih _ eC hC rfl)
      rw [← closure_union] at r
      apply analytic_congr r
      apply closure_near
      filter_upwards [t] with z hz
      simp only [mem_union,mem_ofPred_eq, hz,or_and_right]
    exact empty_closure_germ ((analytic_away h ha).mono fun _ k t => k t.1)
end Oka.Grauert.Normalize
