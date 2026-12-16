module

public import Oka.CutClosedGraph

/-! Open mapping between closed subgroups permits interpolation with a prescribed vanishing condition. -/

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


theorem lift_ideals (P : AddSubgroup E) (Q : AddSubgroup F)
    (hp : let _ := D.metric; IsClosed (P : Set E))
    (hq : let _ := T.metric; IsClosed (Q : Set F))
    (f : E →+ F) (hc : D.cont T f) (h : ∀ x ∈ P, f x ∈ Q)
    (hs : ∀ y ∈ Q, ∃ x ∈ P, f x = y)
    {y : ℕ → F} (hy : T.zero y) (he : ∀ i, y i ∈ Q) :
    ∃ x, D.zero x ∧ (∀ i, x i ∈ P) ∧ ∀ i, f (x i) = y i := by
  let _ := D.metric
  let _ := D.iso
  let _ := D.separable
  let _ := T.metric
  let _ := T.iso
  let _ := D.complete
  let _ := T.complete
  let _ : CompleteSpace P := (show IsClosed (P : Set E) from hp).isComplete.completeSpace_coe
  let _ : CompleteSpace Q := (show IsClosed (Q : Set F) from hq).isComplete.completeSpace_coe
  let _ : IsIsometricVAdd P P := ⟨fun p x z => isometry_add_left p.val x.val z.val⟩
  let _ : IsIsometricVAdd Q Q := ⟨fun p x z => isometry_add_left p.val x.val z.val⟩
  let a : P →+ Q := (f.comp P.subtype).codRestrict Q (fun x => h x.val x.property)
  have ha : Function.Surjective a := by
    intro v
    obtain ⟨u,hu,eu⟩ := hs v.val v.property
    exact ⟨⟨u,hu⟩,Subtype.ext eu⟩
  have ht : Continuous a := ((show Continuous f from hc).comp continuous_subtypeVal).subtype_mk _
  let z : ℕ → Q := fun i => ⟨y i,he i⟩
  obtain ⟨x,hx,e⟩ := Series.lift_null a ha ht (y := z) (tendsto_subtype_rng.mpr hy)
  exact ⟨fun i => (x i).val,(continuous_subtypeVal.tendsto _).comp hx,
    fun i => (x i).property,fun i => congrArg Subtype.val (e i)⟩

end Space

end Oka.Grauert.Cut
