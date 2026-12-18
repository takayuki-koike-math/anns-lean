module

public import Oka.NormalizeBranch

/-! Existence of simultaneous limits at every point by local boundedness and compactness. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [NormedAddCommGroup W] [NormedSpace ℂ W]
variable {Z : Set V} {T : Set W} {u : X → V} {v : V → X}
variable {I : Type} [Fintype I]
variable {L : Filter X}

theorem bounded_limit {ι : Type} (F : Ultrafilter ι) (g : ι → ℂ)
    (h : ∃ C : ℝ, ∀ᶠ z in (F : Filter ι), ‖g z‖ ≤ C) :
    ∃ x : ℂ, Tendsto g (F : Filter ι) (𝓝 x) := by
  obtain ⟨C,t⟩ := h
  have e : (Ultrafilter.map g F : Filter ℂ) ≤ 𝓟 (Metric.closedBall 0 C) := by
    rw [Ultrafilter.coe_map,le_principal_iff,Filter.mem_map]
    exact t.mono fun i hi => Metric.mem_closedBall.mpr (by rwa [dist_zero_right])
  obtain ⟨x,_,hx⟩ := (isCompact_closedBall (0 : ℂ) C).ultrafilter_le_nhds _ e
  exact ⟨x,by rwa [Ultrafilter.coe_map] at hx⟩

theorem branch_of_limits [NeBot L] (t : L ≤ 𝓝[reg A] p)
    (h : ∀ f, Weak A p f → ∃ z : ℂ, Tendsto f L (𝓝 z)) :
    ∃ w : Branch A, w.base = p ∧ ∀ f, Weak A p f → Tendsto f L (𝓝 (w.val f)) := by
  let g (f : X → ℂ) := if k : Weak A p f then (h f k).choose else 0
  have e (f) (k : Weak A p f) : Tendsto f L (𝓝 (g f)) := by
    simp only [g,dite_eq_left k]
    exact (h f k).choose_spec
  exact ⟨⟨p,g,fun f k => by simp [g,k],L,inferInstance,t,e⟩,rfl,e⟩

theorem branch_of_ultrafilter (F : Ultrafilter X) (h : (F : Filter X) ≤ 𝓝[reg A] p) :
    ∃ w : Branch A, w.base = p ∧ ∀ f, Weak A p f → Tendsto f (F : Filter X) (𝓝 (w.val f)) := by
  refine branch_of_limits h (fun f hf => bounded_limit F f ?_)
  obtain ⟨C,t⟩ := weak_iff.mp hf
  exact ⟨C,(t.filter_mono h).mono fun _ e => e.2⟩

theorem onto (a : Atlas A) : Function.Surjective (Branch.base (A := A)) := by
  intro x
  have := mem_closure_iff_nhdsWithin_neBot.mp (dense_reg a x)
  obtain ⟨w,h,_⟩ := branch_of_ultrafilter _ (Ultrafilter.of_le (𝓝[reg A] x))
  exact ⟨w,h⟩

/-- An auxiliary choice of a branch. It is canonical on the regular locus. -/
def lift (a : Atlas A) (x : X) : Branch A := (onto a x).choose

theorem base_lift (a : Atlas A) (x : X) : (lift a x).base = x := (onto a x).choose_spec

theorem lift_val (a : Atlas A) (t : x ∈ reg A) (h : Weak A x f) : (lift a x).val f = f x :=
  ((lift a x).eval_hol (by rw [base_lift]; exact h.hol t)).trans (congrArg f (base_lift a x))
end Oka.Grauert.Normalize
