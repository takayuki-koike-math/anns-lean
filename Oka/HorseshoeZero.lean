module

public import Oka.HorseshoeRows

/-! The short five lemma identifies the middle augmentation with the degree-zero cycles. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category
open scoped Classical
namespace Oka.Grauert.Horseshoe
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
universe v u
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {S : ShortComplex C} {A Z : C}
variable {I : InjectiveResolution S.X₁} {J : InjectiveResolution S.X₃}
variable (T : Twist S I J)


open HomologicalComplex

abbrev start (L : InjectiveResolution A) : A ⟶ L.cocomplex.cycles 0 :=
  L.cocomplex.liftCycles (i := 0) (aug L) 1 (by simp) (aug_diff L)

theorem start_iso (L : InjectiveResolution A) : IsIso (start L) := by
  let b := L.exact₀.lift (L.cocomplex.iCycles 0) (L.cocomplex.iCycles_d 0 1)
  have hb : b ≫ aug L = L.cocomplex.iCycles 0 := L.exact₀.lift_f _ _
  have hm : Mono (aug L) := inferInstanceAs (Mono (L.ι.f 0))
  refine ⟨b,?_,?_⟩
  · rw [← cancel_mono (aug L),assoc,hb,id_comp]
    exact liftCycles_i _ _ _ _ _
  · rw [← cancel_mono (L.cocomplex.iCycles 0),assoc,id_comp]
    exact (congrArg (b ≫ ·) (liftCycles_i _ _ _ _ _)).trans hb

theorem comparison_iso (h : S.ShortExact) : IsIso (comparison T).τ₂ := by
  have h₁ : IsIso (comparison T).τ₁ := start_iso I
  have h₃ : IsIso (comparison T).τ₃ := start_iso J
  refine ShortComplex.isIso₂_of_shortExact_of_isIso₁₃ (comparison T) h ?_
  have hm := (row_exact T).mono_f
  have he := h.epi_g
  refine ShortComplex.ShortExact.mk' (cycles_left_exact _ (row_exact T).exact 0)
    (inferInstanceAs (Mono (cyclesMap (row T).f 0))) ?_
  exact epi_of_epi_fac (comparison T).comm₂₃

abbrev initial := ShortComplex.mk (middleAug T) ((middle T).d 0 1) (middleAug_d T)

theorem initial_exact (h : S.ShortExact) :
    (initial T).Exact ∧ Mono (middleAug T) := by
  have hi := comparison_iso T h
  have hm : (comparison T).τ₂ ≫ (middle T).iCycles 0 = middleAug T :=
    (middle T).liftCycles_i (i := 0) (middleAug T) 1 (by simp) (middleAug_d T)
  have hn : Mono (middleAug T) := hm ▸ inferInstanceAs
    (Mono ((comparison T).τ₂ ≫ (middle T).iCycles 0))
  refine ⟨ShortComplex.exact_of_f_is_kernel _ ?_,hn⟩
  apply KernelFork.IsLimit.ofι'
  intro U k hk
  refine ⟨(middle T).liftCycles (i := 0) k 1 (by simp) hk ≫ inv (comparison T).τ₂,?_⟩
  change _ ≫ middleAug T = _
  rw [← hm,assoc,IsIso.inv_hom_id_assoc,liftCycles_i]

end Oka.Grauert.Horseshoe
