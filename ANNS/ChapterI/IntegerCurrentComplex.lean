module

public import ANNS.ChapterI.ContinuousDualHomology
public import ANNS.ChapterI.GeometricCurrentSigns
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology

/-! # One dimension-reindexed current complex in every integer degree

The actual signed transpose in test degree p is placed in current degree
n-p by mathlib's extension of complexes. Degrees above n are zero objects;
there is no natural-number subtraction that would repeat the endpoint.
Every homology in the image is identified with the actual signed quotient.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open CategoryTheory

namespace ANNS.ContinuousDualComplex
open CurrentSigns

universe u
variable {C : ℕ → Type u} [∀ p,AddCommGroup (C p)] [∀ p,Module ℂ (C p)]
    [∀ p,TopologicalSpace (C p)] [∀ p,ContinuousConstSMul ℂ (C p)]
    (d : ∀ p,C p →L[ℂ] C (p+1)) (hd : ∀ p,(d (p+1)).comp (d p)=0) (n : ℕ)

def signedComplex : ChainComplex (ModuleCat.{u} ℂ) ℕ :=
  complex (scaledTest d (sign n)) (scaledTest_square d hd (sign n))

def integerComplex : CochainComplex (ModuleCat.{u} ℂ) ℤ :=
  (signedComplex d hd n).extend (ComplexShape.embeddingUpIntLE n)

def integerObjectEquiv (p : ℕ) : (integerComplex d hd n).X ((n : ℤ)-p) ≃ₗ[ℂ] Current (C := C) p :=
  ((signedComplex d hd n).extendXIso (ComplexShape.embeddingUpIntLE n) (i := p) rfl).toLinearEquiv

def integerHomologyEquiv (p : ℕ) :
    (integerComplex d hd n).homology ((n : ℤ)-p) ≃ₗ[ℂ]
      Cohomology (scaledTest d (sign n)) (scaledTest_square d hd (sign n)) p :=
  ((signedComplex d hd n).extendHomologyIso (ComplexShape.embeddingUpIntLE n) (j := p) rfl).toLinearEquiv.trans
    (homologyEquiv _ _ p)

def integerUnsignedEquiv (p : ℕ) :
    (integerComplex d hd n).homology ((n : ℤ)-p) ≃ₗ[ℂ] Cohomology d hd p :=
  (integerHomologyEquiv d hd n p).trans (scaledCohomologyEquiv d hd (sign n) (sign_ne_zero n) p)

def integerObjectEquivAt (p : ℕ) (q : ℤ) (h : (n : ℤ)-p=q) :
    (integerComplex d hd n).X q ≃ₗ[ℂ] Current (C := C) p :=
  ((signedComplex d hd n).extendXIso (ComplexShape.embeddingUpIntLE n) (i := p) h).toLinearEquiv

def integerUnsignedEquivAt (p : ℕ) (q : ℤ) (h : (n : ℤ)-p=q) :
    (integerComplex d hd n).homology q ≃ₗ[ℂ] Cohomology d hd p :=
  ((signedComplex d hd n).extendHomologyIso (ComplexShape.embeddingUpIntLE n) (j := p) h).toLinearEquiv.trans
    ((homologyEquiv _ _ p).trans (scaledCohomologyEquiv d hd (sign n) (sign_ne_zero n) p))

theorem integerObject_above (q : ℤ) (hq : (n : ℤ)<q) :
    Subsingleton ((integerComplex d hd n).X q) :=
  ModuleCat.subsingleton_of_isZero ((signedComplex d hd n).isZero_extend_X
    (ComplexShape.embeddingUpIntLE n) q
    ((ComplexShape.notMem_range_embeddingUpIntLE_iff n q).mpr hq))

theorem integerHomology_above (q : ℤ) (hq : (n : ℤ)<q) :
    Subsingleton ((integerComplex d hd n).homology q) :=
  ModuleCat.subsingleton_of_isZero ((HomologicalComplex.exactAt_iff_isZero_homology _ _).mp
    ((signedComplex d hd n).extend_exactAt (ComplexShape.embeddingUpIntLE n) q
      ((ComplexShape.notMem_range_embeddingUpIntLE_iff n q).mpr hq)))

theorem integerObject_below (hz : ∀ p,n<p → Subsingleton (C p)) (q : ℤ) (hq : q<0) :
    Subsingleton ((integerComplex d hd n).X q) := by
  let p := ((n : ℤ)-q).toNat
  have he : (n : ℤ)-(p : ℤ)=q := by dsimp [p]; omega
  have hp : n<p := by dsimp [p]; omega
  let := hz p hp
  let := current_subsingleton (C := C) p
  exact ⟨fun a b ↦ (integerObjectEquivAt d hd n p q he).injective (Subsingleton.elim _ _)⟩

theorem integerHomology_below (hz : ∀ p,n<p → Subsingleton (C p)) (q : ℤ) (hq : q<0) :
    Subsingleton ((integerComplex d hd n).homology q) := by
  let p := ((n : ℤ)-q).toNat
  have he : (n : ℤ)-(p : ℤ)=q := by dsimp [p]; omega
  have hp : n<p := by dsimp [p]; omega
  let := hz p hp
  let := quotient_subsingleton d hd p
  exact ⟨fun a b ↦ (integerUnsignedEquivAt d hd n p q he).injective (Subsingleton.elim _ _)⟩

theorem integer_d (p : ℕ) :
    (integerComplex d hd n).d ((n : ℤ)-(p+1 : ℕ)) ((n : ℤ)-p) ≫
      ModuleCat.ofHom (integerObjectEquiv d hd n p).toLinearMap=
    ModuleCat.ofHom (integerObjectEquiv d hd n (p+1)).toLinearMap ≫
      ModuleCat.ofHom (differential (scaledTest d (sign n)) p).toLinearMap := by
  let K := signedComplex d hd n
  let e := ComplexShape.embeddingUpIntLE (n : ℤ)
  have h : (K.extend e).d (e.f (p+1)) (e.f p) ≫ (K.extendXIso e (i := p) rfl).hom=
      (K.extendXIso e (i := p+1) rfl).hom ≫ K.d (p+1) p := by
    rw [K.extend_d_eq e rfl rfl]
    simp
  simpa [K,e,integerComplex,integerObjectEquiv,signedComplex,complex,ChainComplex.of_d] using h

end ANNS.ContinuousDualComplex
