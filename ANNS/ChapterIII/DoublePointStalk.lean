module

public import ANNS.ChapterIII.DoublePointKernel
public import ANNS.ChapterIII.ThickPoint

/-! # ANNS III.2.31(ii). The two stalk isomorphisms and their values on every ambient germ -/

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

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace Atlas

variable {A : Atlas X} {B : Atlas Y} {C : Atlas Z} {F : X → Y} {G : Y → Z}
    {x : X} {f g : X → ℂ}
variable {U V W : Opens X} {S T : Set X}

namespace DoublePoint

variable {D E : Opens ℂ}

open Oka TrivSqZeroExt
open scoped DualNumber

abbrev stalk (k : ℕ) := LocalRing (power k).object (origin k)

abbrev germ (k : ℕ) : LocalRing line.object (0:ℂ) →+* stalk k :=
  (power k).germRestrict (origin k)

theorem germ_kernel (k : ℕ) :
    RingHom.ker (germ k) = Ideal.span {coordGerm ^ (k+1)} :=
  ((power k).germRestrict_ker (origin k)).trans (power_ideal k)

theorem simple_ideal :
    (power 0).atPoint (0:ℂ) = IsLocalRing.maximalIdeal (LocalRing line.object (0:ℂ)) := by
  rw [power_ideal,← pointIdeal_stalk,germ_ideal,Nat.zero_add,pow_one]

def simple : stalk 0 ≃+* ℂ :=
  ((power 0).stalkQuotient (origin 0)).symm.trans
    ((Ideal.quotEquivOfEq simple_ideal).trans (line.object.residueEquiv (0:ℂ)).symm)

def double : stalk 1 ≃+* DualNumber ℂ :=
  ((power 1).stalkQuotient (origin 1)).symm.trans
    ((Ideal.quotEquivOfEq (power_ideal 1)).trans jetQuotient)

theorem simple_apply (s : LocalRing line.object (0:ℂ)) :
    simple (germ 0 s) = line.object.germValue (0:ℂ) s :=
  congrArg ((Ideal.quotEquivOfEq simple_ideal).trans (line.object.residueEquiv (0:ℂ)).symm)
    (((power 0).stalkQuotient (origin 0)).symm_apply_apply (Ideal.Quotient.mk _ s))

theorem double_apply (s : LocalRing line.object (0:ℂ)) : double (germ 1 s) = taylor s :=
  congrArg ((Ideal.quotEquivOfEq (power_ideal 1)).trans jetQuotient)
    (((power 1).stalkQuotient (origin 1)).symm_apply_apply (Ideal.Quotient.mk _ s))

theorem double_formula (hp : 0 ∈ D) (s : line.Ring D) (f : ℂ → ℂ)
    (hf : AnalyticAt ℂ f 0) (he : ∀ z : D, s.val z = f z.val) :
    double (germ 1 (line.object.space.presheaf.germ D (0:ℂ) hp s)) =
      (⟨f 0,deriv f 0⟩ : DualNumber ℂ) :=
  (double_apply _).trans (taylor_apply hp s f hf he)

end DoublePoint

end Atlas

end ANNS.ChapterIII.ComplexGeometry
