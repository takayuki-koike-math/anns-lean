module

public import ANNS.ChapterI.RotateLines

/-! # Identifying the based universal cover of the circle with the real line
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Function Set Topology Bundle
open scoped Classical
universe u v w

namespace ANNS.AlgebraicTopology.CircleSuspension

open ANNS.CousinData ANNS.CousinData.Flat

open scoped unitInterval

theorem lift_exists :
    ∃ f : C(ℝ,frames.Cover), f 0 = frames.origin.val ∧ frames.project ∘ f = circleCover :=
  (frames.covering.existsUnique_continuousMap_lifts
    ⟨circleCover,circleCover_covering.continuous⟩ 0 frames.origin.val
    ((show frames.project frames.origin.val = 1 from frames.origin.property).trans
      circleCover_zero.symm)).exists

def lift : C(ℝ,frames.Cover) := lift_exists.choose

theorem lift_zero : lift 0 = frames.origin.val := lift_exists.choose_spec.1
theorem lift_proj (s : ℝ) : frames.project (lift s) = circleCover s :=
  congrFun lift_exists.choose_spec.2 s

theorem deck_int (m : ℤ) :
    frames.deck (loopClass (integerLoop m)) frames.origin.val = lift m := by
  let f : C(I,frames.Cover) :=
    ⟨fun t ↦ lift ((m : ℝ) * (t : ℝ)),lift.continuous.comp (by fun_prop)⟩
  have hf : frames.project ∘ f = integerLoop m := funext fun t ↦ lift_proj _
  have h₀ : f 0 = frames.origin.val := by
    change lift ((m : ℝ) * 0) = _
    rw [mul_zero,lift_zero]
  have h := frames.covering.monodromy_eq_apply_one (e := frames.origin) (γ := integerLoop m) hf h₀
  let g := loopClass (integerLoop m)
  change (frames.covering.monodromy g.unop.asHom frames.origin).val =
    lift ((m : ℝ) * 1) at h
  rw [frames.translate_origin,mul_one] at h
  exact h

theorem lift_translate (m : ℤ) (s : ℝ) :
    lift (s + m) = frames.deck (loopClass (integerLoop m)) (lift s) := by
  have h : (fun x : ℝ ↦ lift (x + m)) =
      fun x ↦ frames.deck (loopClass (integerLoop m)) (lift x) := by
    apply frames.covering.eq_of_comp_eq (lift.continuous.comp (by fun_prop))
      ((frames.deck _).continuous.comp lift.continuous) _ 0
    · simp only [comp_apply,zero_add,lift_zero,deck_int]
    · funext t
      simp only [comp_apply,frames.deck_over,lift_proj,circleCover_add,circleCover_int,mul_one]
  exact congrFun h s

theorem lift_deck (g : Pi1 Circle 1) (s : ℝ) :
    frames.deck g (lift s) = lift (s + winding g) := by
  rw [lift_translate,show loopClass (integerLoop (winding g)) = g from
    winding_bijective.1 (winding_integerLoop _)]

theorem lift_surjective : Surjective lift := by
  intro z
  obtain ⟨s,hs⟩ := circleCover_surjective (frames.project z)
  obtain ⟨g,rfl⟩ := frames.deck_orbit z (lift s) (hs.symm.trans (lift_proj s).symm)
  exact ⟨_,(lift_deck g s).symm⟩

theorem lift_injective : Injective lift := by
  intro s t h
  obtain ⟨m,rfl⟩ := (circleCover_eq_iff s t).mp (by rw [← lift_proj,← lift_proj t,h])
  let g := loopClass (integerLoop m)
  rw [lift_translate] at h
  let := frames.universal
  have he : ⇑(frames.deck g) = id :=
    frames.covering.eq_of_comp_eq (frames.deck g).continuous continuous_id rfl (lift t) h
  have hh : frames.covering.monodromy g.unop.asHom frames.origin =
      frames.covering.monodromy (1 : Pi1 Circle 1).unop.asHom frames.origin := by
    rw [frames.translate_origin,frames.translate_origin]
    apply Subtype.ext
    exact (congrFun he frames.origin).trans (frames.translate_one _).symm
  have hg : g = 1 := congrArg (fun a ↦ MulOpposite.op (FundamentalGroup.fromPath a))
    (frames.monodromy_bijective.1 hh)
  have hm : m = 0 := (winding_integerLoop m).symm.trans (by change winding g = 0; simp [hg,winding])
  simp [hm]

def realModel : ℝ ≃ₜ frames.Cover :=
  (Equiv.ofBijective lift ⟨lift_injective,lift_surjective⟩).toHomeomorphOfContinuousOpen
    lift.continuous (IsLocalHomeomorph.of_comp
      (show IsLocalHomeomorph (frames.project ∘ lift) from
        lift_exists.choose_spec.2.symm ▸ circleCover_covering.isLocalHomeomorph)
      frames.covering.isLocalHomeomorph lift.continuous).isOpenMap

end ANNS.AlgebraicTopology.CircleSuspension
