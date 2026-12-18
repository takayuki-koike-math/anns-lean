module

public import ANNS.ChapterIII.DoublePointTaylor

/-! # ANNS III.2.31(ii). The kernel of first order Taylor expansion is exactly the square of the parameter ideal -/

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

theorem taylor_fst_zero (s : LocalRing line.object (0:ℂ)) :
    (taylor s).fst = 0 ↔ coordGerm ∣ s := by
  rw [taylor_fst,line.object.germValue_eq_zero,← pointIdeal_stalk,germ_ideal,Ideal.mem_span_singleton]

theorem kernel_taylor :
    RingHom.ker taylor = Ideal.span ({coordGerm ^ 2} : Set (LocalRing line.object (0:ℂ))) := by
  apply le_antisymm
  · intro a ha
    have he : taylor a = 0 := ha
    obtain ⟨b,rfl⟩ := (taylor_fst_zero a).mp (congrArg TrivSqZeroExt.fst he)
    rw [map_mul,taylor_coord] at he
    have hb : (taylor b).fst = 0 := by
      have e := congrArg TrivSqZeroExt.snd he
      rw [DualNumber.snd_mul,DualNumber.fst_eps,DualNumber.snd_eps,zero_mul,one_mul,zero_add] at e
      exact e
    obtain ⟨c,rfl⟩ := (taylor_fst_zero b).mp hb
    exact Ideal.mem_span_singleton.mpr ⟨c,by rw [pow_two,mul_assoc]⟩
  apply Ideal.span_le.mpr
  rintro _ (rfl : _ = _)
  rw [SetLike.mem_coe, RingHom.mem_ker,map_pow,taylor_coord,DualNumber.eps_pow_two]

def jetQuotient : (LocalRing line.object (0:ℂ) ⧸ Ideal.span ({coordGerm ^ 2} :
    Set (LocalRing line.object (0:ℂ)))) ≃+* DualNumber ℂ :=
  (Ideal.quotEquivOfEq kernel_taylor.symm).trans
    (RingHom.quotientKerEquivOfSurjective taylor_surjective)

theorem jetQuotient_mk (s : LocalRing line.object (0:ℂ)) :
    jetQuotient (Ideal.Quotient.mk _ s) = taylor s := rfl

end DoublePoint

end Atlas

end ANNS.ChapterIII.ComplexGeometry
