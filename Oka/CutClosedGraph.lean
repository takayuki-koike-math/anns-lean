module

public import Oka.CutSpaces

/-! Closed graph and open mapping for the metrizable additive groups underlying the section spaces. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology Classical
namespace Oka.Grauert.Cut
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
namespace Space
variable {E F : Type} [AddCommGroup E] [AddCommGroup F]
variable (D : Space E) (T : Space F)


theorem lift_closed (P : AddSubgroup E) (hp : let _ := D.metric; IsClosed (P : Set E))
    (f : P →+ F) (hc : let _ := D.metric; let _ := T.metric; Continuous f)
    (hs : Function.Surjective f) {y : ℕ → F} (hy : T.zero y) :
    ∃ x : ℕ → P, D.zero (fun i => (x i).val) ∧ ∀ i, f (x i) = y i := by
  let _ := D.metric
  let _ := D.iso
  let _ := D.separable
  let _ := T.metric
  let _ := T.iso
  let _ := D.complete
  let _ := T.complete
  let _ : CompleteSpace P := (show IsClosed (P : Set E) from hp).isComplete.completeSpace_coe
  let _ : IsIsometricVAdd P P := ⟨fun p x z => isometry_add_left p.val x.val z.val⟩
  obtain ⟨x,hx,he⟩ := Series.lift_null f hs hc hy
  exact ⟨x,(continuous_subtypeVal.tendsto _).comp hx,he⟩

theorem closed_graph (f : E →+ F)
    (hc : let _ := D.metric; let _ := T.metric; IsClosed {p : E × F | f p.1 = p.2}) :
    D.cont T f := by
  let _ := D.metric
  let _ := T.metric
  let _ := D.add
  let _ := T.add
  let P : AddSubgroup (E × F) := {
    carrier := {p | f p.1 = p.2}
    zero_mem' := map_zero f
    add_mem' := fun {x y} hx hy => (map_add f x.1 y.1).trans (congrArg₂ (· + ·) hx hy)
    neg_mem' := fun {x} hx => (map_neg f x.1).trans (congrArg Neg.neg hx) }
  let a := (AddMonoidHom.fst E F).comp P.subtype
  have hs : Function.Surjective a := fun x => ⟨⟨(x,f x),rfl⟩,rfl⟩
  apply continuous_iff_seqContinuous.mpr
  intro x z hz
  obtain ⟨u,hu,he⟩ := (D.prod T).lift_closed D P hc a
    (continuous_fst.comp continuous_subtypeVal) hs (tendsto_sub_nhds_zero_iff.mpr hz)
  apply tendsto_sub_nhds_zero_iff.mp
  have eq (i) : f (x i) - f z = (u i).val.2 := by
    rw [← map_sub,← he]
    exact (u i).property
  simp only [Function.comp_def,eq]
  exact (continuous_snd.tendsto _).comp (show Tendsto (fun i => (u i).val) atTop (𝓝 0) from hu)

end Space

end Oka.Grauert.Cut
