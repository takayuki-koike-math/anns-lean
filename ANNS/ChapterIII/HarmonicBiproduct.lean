module

public import ANNS.ChapterIII.HarmonicArrows

/-! # ANNS III.2.78. The middle sheaf of (170) is the complex-linear biproduct of the two function sheaves. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y : TopCat.{0}}
    {n m k : ℕ}
namespace HarmonicSequence

open Atlas ANNS.ChapterIII.Pluriharmonic
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open scoped ComplexConjugate
attribute [local instance] OrderedCech.has_ext

variable {A : Atlas X} {U V : Opens X} {x : X} {f g : X → ℂ}

open GermCondition

def GermCondition.linear {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module ℂ M]
    [Module ℂ N] (P : GermCondition X M) (Q : GermCondition X N)
    (e : M →ₗ[ℂ] N) (he : ∀ {s x}, P.holds s x → Q.holds (e ∘ s) x) :
    P.functions.sheaf ⟶ Q.functions.sheaf :=
  P.functions.map _ e (by
    intro U s hs
    apply (Q.section_iff (g := e ∘ extZero s)
      (fun y ↦ congrArg e (extZero_eq s y))).mpr
    exact fun y hy ↦ he (hs y hy))

def direct (A : Atlas X) :
    BinaryBicone (hol A).functions.sheaf (anti A).functions.sheaf where
  pt := (pairs A).functions.sheaf
  fst := (pairs A).linear _ (LinearMap.fst _ _ _) fun h ↦ h.1
  snd := (pairs A).linear _ (LinearMap.snd _ _ _) fun h ↦ h.2
  inl := (hol A).linear (pairs A) (LinearMap.inl _ _ _) fun {_s x} h ↦ ⟨h,(anti A).zero x⟩
  inr := (anti A).linear (pairs A) (LinearMap.inr _ _ _) fun {_s x} h ↦ ⟨(hol A).zero x,h⟩
  inl_fst := rfl
  inl_snd := rfl
  inr_fst := rfl
  inr_snd := rfl

def direct_bilimit (A : Atlas X) : (direct A).IsBilimit :=
  isBinaryBilimitOfTotal _ (by
    ext U s
    apply Subtype.ext
    funext y
    exact Prod.ext (add_zero (s.val y).1) (zero_add (s.val y).2))

end HarmonicSequence

end ANNS.ChapterIII.ComplexGeometry
