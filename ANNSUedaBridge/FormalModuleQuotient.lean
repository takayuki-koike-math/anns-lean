module

public import ANNSUedaBridge.FormalModulePowers
public import ANNS.ChapterII.TensorStalkExact

/-! # ANNS IV.2.19. Analytic finite jets and the kernel of their evaluation on stalks -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open scoped Classical
namespace FormalPrinciple.Change

variable {R : LocRingSpC} {J D : DefiningIdeal R} {C : Set R.space} {U V : Opens C}
    {x : R.space} {m n : ℕ} {A B : Opens R.space} {p : J.base}

open ModuleTower
namespace FormalSpace.Completed
open JetStage

variable {M N P : Sh R} {L : Type}

open CategoryTheory.Limits
theorem exactAt {S : ShortComplex (Sh R)} (h : S.Exact) (x : R.space) :
    Function.Exact (atMap S.f x) (atMap S.g x) :=
  (TensorStalk.exact_iff (X := R.space.toRingedSpace) S).mp h x

theorem at_injective (f : M ⟶ N) [Mono f] (x : R.space) : Injective (atMap f x) :=
  (TensorStalk.mono_iff (X := R.space.toRingedSpace) f).mp inferInstance x

theorem at_surjective (f : M ⟶ N) [Epi f] (x : R.space) : Surjective (atMap f x) :=
  (TensorStalk.epi_iff (X := R.space.toRingedSpace) f).mp inferInstance x

theorem ker_coherent (f : M ⟶ N) (hm : Coherent M) (hn : Coherent N) :
    Coherent (kernel f) :=
  (coherent_iff_oka _).mpr (Oka.Grauert.kernel_coherent f
    ((coherent_iff_oka _).mp hm) ((coherent_iff_oka _).mp hn))

theorem kernelAt (f : M ⟶ N) (x : R.space) :
    Function.Exact (atMap (kernel.ι f) x) (atMap f x) :=
  exactAt (R := R) (ShortComplex.exact_kernel f) x

namespace Powers

abbrev quotient (J : DefiningIdeal R) (M : Sh R) (n : ℕ) : Sh R :=
  cokernel (inc J M n)

abbrev proj (J : DefiningIdeal R) (M : Sh R) (n : ℕ) : M ⟶ quotient J M n :=
  cokernel.π (inc J M n)

abbrev seq (J : DefiningIdeal R) (M : Sh R) (n : ℕ) :=
  ShortComplex.mk (inc J M n) (proj J M n) (cokernel.condition _)

theorem short (J : DefiningIdeal R) (M : Sh R) (n : ℕ) : (seq J M n).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel _) inferInstance inferInstance

variable (h : IsComplexSpace R) (hj : J.IsCoherent) (k : Coherent M)
include h hj k

theorem quotient_coherent (n : ℕ) : Coherent (quotient J M n) :=
  (coherent_iff_oka _).mpr (Oka.Grauert.cokernel_coherent (inc J M n)
    (isFiniteType_of_local (coherent h hj k n).1) ((coherent_iff_oka _).mp k))

theorem proj_zero (n : ℕ) (z : At M x) :
    atMap (proj J M n) x z = 0 ↔ z ∈ part (J.atPoint x) (At M x) n := by
  rw [← image h hj k]
  exact exactAt (short J M n).exact x z

theorem proj_eq (n : ℕ) (z w : At M x) :
    atMap (proj J M n) x z = atMap (proj J M n) x w ↔
      reduce (J.atPoint x) (At M x) n z = reduce (J.atPoint x) (At M x) n w := by
  rw [← sub_eq_zero,← map_sub,proj_zero h hj k,eq_reduce]

def equiv (n : ℕ) (x : R.space) :
    (At M x ⧸ part (J.atPoint x) (At M x) n) ≃ₗ[LocalRing R x] At (quotient J M n) x :=
  let f := atMap (proj J M n) x
  let e : part (J.atPoint x) (At M x) n = LinearMap.ker f :=
    Submodule.ext fun z => (proj_zero h hj k n z).symm
  (Submodule.quotEquivOfEq _ _ e).trans
    (LinearMap.quotKerEquivOfSurjective f (at_surjective _ _))

theorem equiv_mk (n : ℕ) (z : At M x) :
    equiv h hj k n x (reduce (J.atPoint x) (At M x) n z) = atMap (proj J M n) x z := rfl

end Powers

end FormalSpace.Completed
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
