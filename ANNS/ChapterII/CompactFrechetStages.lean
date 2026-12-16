module

public import ANNS.ChapterII.CompactFrechetOpen
public import ANNS.ChapterII.CompactFrechetScalar
public import ANNS.ChapterI.LinearInducedTopology

/-! # II.3.118. Transfer of the quotient topology to cohomology of each open union -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.Comparison.FrechetCech

universe u

variable {X : TopCat.{u}} {ι κ : Type u} {n : ℕ}
open ANNS.NonnegativeCohomology


variable {F : AbSheaf X} [SectionSpaces F] {U : ι → Opens X} {V : κ → Opens X}
    (hu : Along.OnUnion F U) (hv : Along.OnUnion F V) (n : ℕ)

theorem unionEquiv_smul (z : ℂ) (a : Q F U n) :
    unionEquiv F U hu n (z • a) =
      Sheaf.H.map (Trace.map (iSup U : Opens X) (scalar F z)) n (unionEquiv F U hu n a) := by
  change kappa _ n hu.1
    (Trace.onCoh (iSup U : Opens X) F U n (cechEquiv F U n (z • a))) = _
  rw [cechEquiv_smul,onCoh_natural,kappa_natural]
  rfl

@[instance_reducible]
def unionModule : Module ℂ (Hs (Trace.inv (iSup U : Opens X) F) n) :=
  (unionEquiv F U hu n).symm.module ℂ

def unionLinear :
    letI := unionModule hu n
    Q F U n ≃ₗ[ℂ] Hs (Trace.inv (iSup U : Opens X) F) n :=
  ((unionEquiv F U hu n).symm.linearEquiv ℂ).symm

theorem unionModule_action (z : ℂ) (x : Hs (Trace.inv (iSup U : Opens X) F) n) :
    letI := unionModule hu n
    z • x = Sheaf.H.map (Trace.map (iSup U : Opens X) (scalar F z)) n x := by
  let := unionModule hu n
  obtain ⟨a,rfl⟩ := (unionLinear hu n).surjective x
  rw [← map_smul]
  exact unionEquiv_smul hu n z a

abbrev OpenGroup :=
  letI := unionModule hu n
  LinearInducedTopology.Model (unionLinear hu n).symm

def unionHomeo : Q F U n ≃L[ℂ] OpenGroup hu n := by
  let := unionModule hu n
  exact (LinearInducedTopology.equiv (unionLinear hu n).symm).symm

theorem unionHomeo_apply (x : Q F U n) :
    (unionHomeo hu n x : Hs (Trace.inv (iSup U : Opens X) F) n) = unionEquiv F U hu n x := rfl

theorem open_locally_convex [Finite ι] (hf : FrechetIntersections F U) :
    PolynormableSpace ℂ (OpenGroup hu n) := by
  have := (quotient_locally_convex F U hf n).1
  exact ((unionHomeo hu n).symm.toHomeomorph.isInducing.withSeminorms
    (f := (unionHomeo hu n).symm.toLinearEquiv.toLinearMap)
    (PolynormableSpace.withSeminorms ℂ (Q F U n))).toPolynormableSpace

def openRestriction (r : Refinement U V) : OpenGroup hu n →L[ℂ] OpenGroup hv n :=
  (unionHomeo hv n).toContinuousLinearMap.comp
    ((pullQ F r n).comp (unionHomeo hu n).symm.toContinuousLinearMap)

theorem openRestriction_apply (r : Refinement U V) (x : Q F U n) :
    openRestriction hu hv n r (unionHomeo hu n x) = unionHomeo hv n (pullQ F r n x) := by
  change unionHomeo hv n (pullQ F r n ((unionHomeo hu n).symm _)) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]

theorem openRestriction_independent (r s : Refinement U V) :
    openRestriction hu hv n r = openRestriction hu hv n s := by
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨a,rfl⟩ := (unionHomeo hu n).surjective x
  rw [openRestriction_apply,openRestriction_apply,pullQ_independent F r s]


end ANNS.ChapterII.OrderedCech.Comparison.FrechetCech
