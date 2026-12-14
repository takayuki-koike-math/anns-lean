module

public import ANNS.ChapterI.DualHomology

/-! # ANNS I.5.9: dual homology over a field

An algebraic proof by extension of linear maps. No finite-dimensionality is
assumed. The isomorphism's forward map is the natural evaluation map of I.5.7.
-/

@[expose] public section

noncomputable section

namespace ANNS.DualHomology

variable {K A B C M : Type*} [Field K]
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    [AddCommGroup C] [Module K C] [AddCommGroup M] [Module K M]
variable (f : A →ₗ[K] B) (g : B →ₗ[K] C) (hfg : g.comp f = 0)

/-- Over a field, every dual cycle that vanishes on homology is a dual boundary. -/
theorem ker_pairing_le_dualBoundaries :
    (pairing (M := M) f g hfg).ker ≤ (dualToCycles (M := M) f g hfg).range := by
  intro u hu
  have hz : g.ker ≤ u.1.ker := by
    intro x hx
    exact congr($(show pairing f g hfg u = 0 from hu) (Submodule.Quotient.mk ⟨x, hx⟩))
  let v : g.range →ₗ[K] M := factorOnRange g u.1 hz
  obtain ⟨w, hw⟩ := v.exists_extend
  refine ⟨w, ?_⟩
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  have he := congr($hw ⟨g x, ⟨x, rfl⟩⟩)
  change w (g x) = u.1 x
  change w (g x) = factorOnRange g u.1 hz (g.rangeRestrict x) at he
  rw [factorOnRange_apply] at he
  exact he

/-- Injectivity of the natural dual-homology map over a field. -/
theorem iota_injective : Function.Injective (iota (M := M) f g hfg) := by
  apply LinearMap.ker_eq_bot.mp
  exact Submodule.ker_liftQ_eq_bot _ _ _ (ker_pairing_le_dualBoundaries f g hfg)

/-- Surjectivity follows by extending a functional from the cycle subspace. -/
theorem iota_surjective : Function.Surjective (iota (M := M) f g hfg) := by
  intro φ
  let v : g.ker →ₗ[K] M := φ.comp (toCycles f g hfg).range.mkQ
  obtain ⟨w, hw⟩ := v.exists_extend
  have hwf : (precomp (M := M) f) w = 0 := by
    apply LinearMap.ext
    intro a
    have he := congr($hw (toCycles f g hfg a))
    change w (f a) = 0
    have hz : (toCycles f g hfg).range.mkQ (toCycles f g hfg a) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨a, rfl⟩
    change w (f a) = φ ((toCycles f g hfg).range.mkQ (toCycles f g hfg a)) at he
    rw [hz, map_zero] at he
    exact he
  refine ⟨Submodule.Quotient.mk ⟨w, hwf⟩, ?_⟩
  apply LinearMap.ext
  intro x
  obtain ⟨x, rfl⟩ := (toCycles f g hfg).range.mkQ_surjective x
  exact congr($hw x)

/-- The natural evaluation map is a linear isomorphism over a field. -/
def equivalence : Dual (M := M) f g hfg ≃ₗ[K] (Homology f g hfg →ₗ[K] M) :=
  LinearEquiv.ofBijective (iota f g hfg) ⟨iota_injective f g hfg, iota_surjective f g hfg⟩

end ANNS.DualHomology

namespace ANNS.ChapterI

/-- I.5.9, for arbitrary vector spaces; the forward map is the map in I.5.7–8. -/
noncomputable def corollary_5_9 {K A B C : Type*} [Field K]
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    [AddCommGroup C] [Module K C] (f : A →ₗ[K] B) (g : B →ₗ[K] C) (hfg : g.comp f = 0) :
    DualHomology.Dual (M := K) f g hfg ≃ₗ[K] (DualHomology.Homology f g hfg →ₗ[K] K) :=
  DualHomology.equivalence f g hfg

end ANNS.ChapterI
