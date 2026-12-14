module

public import ANNS.ChapterI.TopologicalDualCohomology

/-! # Removing nonzero degree signs from the actual dual complex

Signed current differentials have the same cycles and boundaries as the
transpose complex. The comparison preserves the actual evaluation pairing.
The two signs are explicit scalars, and their nonvanishing is required.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology

namespace ANNS.TopologicalCohomology

variable {A B C : Type*} [AddCommGroup A] [Module ℂ A] [TopologicalSpace A]
    [AddCommGroup B] [Module ℂ B] [TopologicalSpace B] [IsTopologicalAddGroup B]
    [AddCommGroup C] [Module ℂ C] [TopologicalSpace C]
    (f : A →L[ℂ] B) (g : B →L[ℂ] C) (hfg : g.comp f=0) (s t : ℂ)

def signedCycles : Submodule ℂ (StrongDual ℂ B) := (s • ContinuousLinearMap.precomp ℂ f).ker

instance instSignedDualCohomology1 : AddCommGroup (signedCycles f s) := (signedCycles f s).addCommGroup
instance instSignedDualCohomology2 : Module ℂ (signedCycles f s) := (signedCycles f s).module

def signedBoundary : StrongDual ℂ C →L[ℂ] signedCycles f s :=
  (t • ContinuousLinearMap.precomp ℂ g).codRestrict _ (fun l ↦ by
    apply ContinuousLinearMap.ext
    intro a
    change s*(t*l (g (f a)))=0
    rw [show g (f a)=0 from congrArg (fun L : A →L[ℂ] C ↦ L a) hfg,map_zero,mul_zero,mul_zero])

abbrev SignedDualCohomology := signedCycles f s ⧸ (signedBoundary f g hfg s t).range

omit g hfg t [IsTopologicalAddGroup B] in
theorem signedCycles_eq (hs : s ≠ 0) : signedCycles f s=dualCycles f := by
  ext l
  change s • (ContinuousLinearMap.precomp ℂ f l)=0 ↔ ContinuousLinearMap.precomp ℂ f l=0
  constructor
  · intro h
    ext a
    have he := congrArg (fun x : StrongDual ℂ A ↦ x a) h
    change s*l (f a)=0 at he
    exact (mul_eq_zero.mp he).resolve_left hs
  · intro h
    ext a
    have he := congrArg (fun x : StrongDual ℂ A ↦ x a) h
    change l (f a)=0 at he
    change s*l (f a)=0
    rw [he,mul_zero]

def signedCyclesEquiv (hs : s ≠ 0) : signedCycles f s ≃ₗ[ℂ] dualCycles f :=
  LinearEquiv.ofEq _ _ (signedCycles_eq f s hs)

omit [IsTopologicalAddGroup B] in
theorem signedCyclesEquiv_val (hs : s ≠ 0) (l : signedCycles f s) :
    (signedCyclesEquiv f s hs l).val=l.val := rfl

omit [IsTopologicalAddGroup B] in
theorem signedBoundary_range (hs : s ≠ 0) (ht : t ≠ 0) :
    (signedBoundary f g hfg s t).range.map (signedCyclesEquiv f s hs).toLinearMap=
      (dualBoundary f g hfg).range := by
  apply le_antisymm
  · rintro _ ⟨l,⟨u,rfl⟩,rfl⟩
    refine ⟨t • u,?_⟩
    apply Subtype.ext
    ext b
    rfl
  · rintro _ ⟨u,rfl⟩
    refine ⟨signedBoundary f g hfg s t (t⁻¹ • u),⟨_,rfl⟩,?_⟩
    apply Subtype.ext
    ext b
    change t*(t⁻¹*u (g b))=u (g b)
    rw [← mul_assoc,mul_inv_cancel₀ ht,one_mul]

def signedDualEquiv (hs : s ≠ 0) (ht : t ≠ 0) :
    SignedDualCohomology f g hfg s t ≃ₗ[ℂ] DualCohomology f g hfg :=
  Submodule.Quotient.equiv _ _ (signedCyclesEquiv f s hs) (signedBoundary_range f g hfg s t hs ht)

omit [IsTopologicalAddGroup B] in
theorem signedDualEquiv_mk (hs : s ≠ 0) (ht : t ≠ 0) (l : signedCycles f s) :
    signedDualEquiv f g hfg s t hs ht (Submodule.Quotient.mk l)=
      Submodule.Quotient.mk (signedCyclesEquiv f s hs l) := rfl

def signedPairing (hs : s ≠ 0) (ht : t ≠ 0) :
    SignedDualCohomology f g hfg s t →ₗ[ℂ] StrongDual ℂ (Cohomology f g hfg) :=
  (iota f g hfg).comp (signedDualEquiv f g hfg s t hs ht).toLinearMap

omit [IsTopologicalAddGroup B] in
theorem signedPairing_mk (hs : s ≠ 0) (ht : t ≠ 0)
    (l : signedCycles f s) (η : g.ker) :
    signedPairing f g hfg s t hs ht (Submodule.Quotient.mk l) (Submodule.Quotient.mk η)=
      l.val η.val := rfl

end ANNS.TopologicalCohomology
