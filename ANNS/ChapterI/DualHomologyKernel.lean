module

public import ANNS.ChapterI.DualHomology

/-! # The kernel calculation underlying ANNS I.5.7(i) -/

@[expose] public section

noncomputable section

namespace ANNS.DualHomology

variable {R A B C M : Type*} [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] [AddCommGroup M] [Module R M]
variable (f : A →ₗ[R] B) (g : B →ₗ[R] C) (hfg : g.comp f = 0)

/-- A functional on `im g` pulls back to a dual cycle. -/
def fromRange : (g.range →ₗ[R] M) →ₗ[R] (precomp (M := M) f).ker where
  toFun v := ⟨v.comp g.rangeRestrict, by
    apply LinearMap.ext
    intro a
    change v (g.rangeRestrict (f a)) = 0
    rw [show g.rangeRestrict (f a) = 0 from Subtype.ext (congr($hfg a)), map_zero]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Functionals on `im g` give exactly the kernel of the natural map. -/
def toIotaKernel : (g.range →ₗ[R] M) →ₗ[R] (iota (M := M) f g hfg).ker :=
  ((dualToCycles f g hfg).range.mkQ.comp (fromRange f g hfg)).codRestrict _ (by
    intro v
    apply LinearMap.ext
    intro x
    obtain ⟨x, rfl⟩ := (toCycles f g hfg).range.mkQ_surjective x
    change v (g.rangeRestrict x.1) = 0
    rw [show g.rangeRestrict x.1 = 0 from Subtype.ext x.2, map_zero])

/-- The only functionals on the image that vanish in dual homology are restrictions from `C`. -/
theorem toIotaKernel_ker :
    (toIotaKernel (M := M) f g hfg).ker = (precomp (M := M) g.range.subtype).range := by
  ext v
  constructor
  · intro hv
    have hz : (dualToCycles f g hfg).range.mkQ (fromRange f g hfg v) = 0 :=
      congrArg Subtype.val hv
    obtain ⟨w, hw⟩ := (Submodule.Quotient.mk_eq_zero _).mp hz
    refine ⟨w, ?_⟩
    apply LinearMap.ext
    rintro ⟨_, b, rfl⟩
    exact congr($(congrArg Subtype.val hw) b)
  · rintro ⟨w, rfl⟩
    apply Subtype.ext
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨w, rfl⟩

/-- Every kernel class comes from a functional on the image; no extension hypothesis is needed. -/
theorem toIotaKernel_surjective : Function.Surjective (toIotaKernel (M := M) f g hfg) := by
  intro z
  obtain ⟨u, hu⟩ := (dualToCycles (M := M) f g hfg).range.mkQ_surjective z.1
  have hz : iota f g hfg ((dualToCycles f g hfg).range.mkQ u) = 0 := hu ▸ z.2
  have hker : g.ker ≤ u.1.ker := by
    intro x hx
    exact congr($hz (Submodule.Quotient.mk ⟨x, hx⟩))
  refine ⟨factorOnRange g u.1 hker, ?_⟩
  apply Subtype.ext
  change (dualToCycles f g hfg).range.mkQ _ = z.1
  rw [← hu]
  congr 1
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  change factorOnRange g u.1 hker (g.rangeRestrict x) = u.1 x
  exact factorOnRange_apply g u.1 hker x

/-- The kernel is the cokernel of restriction `Hom(C,M) → Hom(im g,M)`. -/
def kernelEquivCokernelRestriction :
    (iota (M := M) f g hfg).ker ≃ₗ[R]
      ((g.range →ₗ[R] M) ⧸ (precomp (M := M) g.range.subtype).range) := by
  let F := toIotaKernel (M := M) f g hfg
  let e₁ := F.quotKerEquivOfSurjective (toIotaKernel_surjective (M := M) f g hfg)
  let e₂ := Submodule.quotEquivOfEq F.ker (precomp (M := M) g.range.subtype).range
    (toIotaKernel_ker (M := M) f g hfg)
  exact e₁.symm.trans e₂

end ANNS.DualHomology
