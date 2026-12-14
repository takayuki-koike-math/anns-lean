module

public import ANNS.ChapterI.DualHomology

/-! # The cokernel injection underlying ANNS I.5.7(ii) -/

@[expose] public section

namespace ANNS.DualHomology

variable {R A B C M : Type*} [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] [AddCommGroup M] [Module R M]
variable (f : A →ₗ[R] B) (g : B →ₗ[R] C) (hfg : g.comp f = 0)

/-- Restrict a homology functional to cycles, modulo restrictions of functionals on `B`. -/
def cokernelCandidate : (Homology f g hfg →ₗ[R] M) →ₗ[R]
    ((g.ker →ₗ[R] M) ⧸ (precomp (M := M) g.ker.subtype).range) :=
  (precomp g.ker.subtype).range.mkQ.comp (precomp (toCycles f g hfg).range.mkQ)

/-- A functional gives zero in the restriction cokernel exactly when it is in the image of `ι`. -/
theorem cokernelCandidate_ker :
    (cokernelCandidate (M := M) f g hfg).ker = (iota (M := M) f g hfg).range := by
  ext φ
  constructor
  · intro hφ
    obtain ⟨w, hw⟩ := (Submodule.Quotient.mk_eq_zero _).mp hφ
    have hwf : (precomp (M := M) f) w = 0 := by
      apply LinearMap.ext
      intro a
      have he := congr($hw (toCycles f g hfg a))
      change w (f a) = 0
      change w (f a) = φ ((toCycles f g hfg).range.mkQ (toCycles f g hfg a)) at he
      have hz : (toCycles f g hfg).range.mkQ (toCycles f g hfg a) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr ⟨a, rfl⟩
      rw [hz, map_zero] at he
      exact he
    refine ⟨Submodule.Quotient.mk ⟨w, hwf⟩, ?_⟩
    apply LinearMap.ext
    intro x
    obtain ⟨x, rfl⟩ := (toCycles f g hfg).range.mkQ_surjective x
    exact congr($hw x)
  · rintro ⟨z, rfl⟩
    obtain ⟨u, rfl⟩ := (dualToCycles (M := M) f g hfg).range.mkQ_surjective z
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨u.1, rfl⟩

/-- The cokernel of `ι` embeds into the cokernel of restriction to `ker g`. -/
def cokernelToRestriction :
    ((Homology f g hfg →ₗ[R] M) ⧸ (iota (M := M) f g hfg).range) →ₗ[R]
      ((g.ker →ₗ[R] M) ⧸ (precomp (M := M) g.ker.subtype).range) :=
  (iota f g hfg).range.liftQ (cokernelCandidate f g hfg)
    (le_of_eq (cokernelCandidate_ker f g hfg).symm)

/-- Injectivity of the map into the restriction cokernel, valid over every commutative ring. -/
theorem cokernelToRestriction_injective :
    Function.Injective (cokernelToRestriction (M := M) f g hfg) := by
  apply LinearMap.ker_eq_bot.mp
  exact Submodule.ker_liftQ_eq_bot' _ _ (cokernelCandidate_ker f g hfg).symm

end ANNS.DualHomology
