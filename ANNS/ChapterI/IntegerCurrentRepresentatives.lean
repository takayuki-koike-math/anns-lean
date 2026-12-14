module

public import ANNS.ChapterI.IntegerCurrentMaps
public import ANNS.ChapterI.ContinuousDualHomologyRepresentatives
public import ANNS.ChapterI.IntegerCochainRepresentatives
public import ANNS.ChapterI.ModuleHomologyExtensionRepresentatives

/-! # The signed integer current equivalence preserves actual representatives

The proof uses mathlib's extension-cycle and extension-homology isomorphisms.
It includes zero test degree and does not replace the comparison by a chosen
abstract isomorphism of vector spaces.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open CategoryTheory

namespace ANNS.ContinuousDualComplex

universe u
variable {C : ℕ → Type u} [∀ p,AddCommGroup (C p)] [∀ p,Module ℂ (C p)]
    [∀ p,TopologicalSpace (C p)] [∀ p,ContinuousConstSMul ℂ (C p)]
    (d : ∀ p,C p →L[ℂ] C (p+1)) (hd : ∀ p,(d (p+1)).comp (d p)=0) (n : ℕ)

local instance (p : ℕ) : AddCommGroup (cycles d p) := (cycles d p).addCommGroup
local instance (p : ℕ) : Module ℂ (cycles d p) := (cycles d p).module
local instance (p : ℕ) : AddCommGroup (cycles (scaledTest d (CurrentSigns.sign n)) p) :=
  (cycles (scaledTest d (CurrentSigns.sign n)) p).addCommGroup
local instance (p : ℕ) : Module ℂ (cycles (scaledTest d (CurrentSigns.sign n)) p) :=
  (cycles (scaledTest d (CurrentSigns.sign n)) p).module

def integerScaledCycle (p : ℕ) (q : ℤ) (h : (n : ℤ)-p=q)
    (x : (integerComplex d hd n).X q)
    (hx : (integerComplex d hd n).d q (q+1) x=0) :
    cycles (scaledTest d (CurrentSigns.sign n)) p := by
  refine ⟨integerObjectEquivAt d hd n p q h x,?_⟩
  cases p with
  | zero => trivial
  | succ p =>
    change differential (scaledTest d (CurrentSigns.sign n)) p
      (integerObjectEquivAt d hd n (p+1) q h x)=0
    have hh := integer_d_object d hd n p q (q+1) h (by omega) x
    rw [hx,map_zero] at hh
    exact hh.symm

theorem integerUnsignedEquivAt_cyclesMk (p : ℕ) (q : ℤ) (h : (n : ℤ)-p=q)
    (x : (integerComplex d hd n).X q)
    (hx : (integerComplex d hd n).d q (q+1) x=0) :
    integerUnsignedEquivAt d hd n p q h
      (((integerComplex d hd n).homologyπ q).hom
        ((integerComplex d hd n).cyclesMk x (q+1) (by simp) hx))=
      classOf d hd p (scaledCyclesEquiv d (CurrentSigns.sign n) (CurrentSigns.sign_ne_zero n) p
        (integerScaledCycle d hd n p q h x hx)) := by
  let a := integerScaledCycle d hd n p q h x hx
  have hh : ((signedComplex d hd n).extendHomologyIso (ComplexShape.embeddingUpIntLE n) h).hom.hom
      (((integerComplex d hd n).homologyπ q).hom
        ((integerComplex d hd n).cyclesMk x (q+1) (by simp) hx))=
      homologyClass (scaledTest d (CurrentSigns.sign n))
        (scaledTest_square d hd (CurrentSigns.sign n)) p a := by
    exact ModuleHomologyRepresentatives.extendHomologyIso_cyclesMk (signedComplex d hd n)
      (ComplexShape.embeddingUpIntLE n) p q h ((ComplexShape.down ℕ).next p) rfl (q+1) (by simp)
      x hx a.val (cycle_next_zero _ _ p a) rfl
  change scaledCohomologyEquiv d hd (CurrentSigns.sign n) (CurrentSigns.sign_ne_zero n) p
    (homologyEquiv (scaledTest d (CurrentSigns.sign n))
      (scaledTest_square d hd (CurrentSigns.sign n)) p
      (((signedComplex d hd n).extendHomologyIso (ComplexShape.embeddingUpIntLE n) h).hom.hom
        (((integerComplex d hd n).homologyπ q).hom
          ((integerComplex d hd n).cyclesMk x (q+1) (by simp) hx))))=_
  rw [hh,homologyEquiv_homologyClass,scaledCohomologyEquiv_classOf]

variable (hz : ∀ p,n<p → Subsingleton (C p))

def nonnegativeUnsignedEquiv (p q : ℕ) (h : p+q=n) :
    NonnegativeCohomology.Cohomology (IntegerCochain.d (integerComplex d hd n))
      (IntegerCochain.d_square (integerComplex d hd n)) q ≃ₗ[ℂ] Cohomology d hd p := by
  let : Subsingleton ((integerComplex d hd n).X (-1)) := integerObject_below d hd n hz (-1) (by norm_num)
  exact (IntegerCochain.homologyEquiv (integerComplex d hd n) q).symm.trans
    (integerUnsignedEquivAt d hd n p q (by omega))

theorem nonnegativeUnsignedEquiv_classOf (p q : ℕ) (h : p+q=n)
    (a : NonnegativeCohomology.cycles (IntegerCochain.d (integerComplex d hd n)) q) :
    nonnegativeUnsignedEquiv d hd n hz p q h
      (NonnegativeCohomology.classOf _ (IntegerCochain.d_square (integerComplex d hd n)) q a)=
      classOf d hd p (scaledCyclesEquiv d (CurrentSigns.sign n) (CurrentSigns.sign_ne_zero n) p
        (integerScaledCycle d hd n p q (by omega) a.val (by exact a.property))) := by
  let : Subsingleton ((integerComplex d hd n).X (-1)) := integerObject_below d hd n hz (-1) (by norm_num)
  rw [← IntegerCochain.homologyEquiv_homologyClass (integerComplex d hd n) q a]
  change integerUnsignedEquivAt d hd n p q _
    ((IntegerCochain.homologyEquiv (integerComplex d hd n) q).symm
      (IntegerCochain.homologyEquiv (integerComplex d hd n) q
        (IntegerCochain.homologyClass (integerComplex d hd n) q a)))=_
  rw [LinearEquiv.symm_apply_apply]
  exact integerUnsignedEquivAt_cyclesMk d hd n p q (by omega) a.val _

end ANNS.ContinuousDualComplex
