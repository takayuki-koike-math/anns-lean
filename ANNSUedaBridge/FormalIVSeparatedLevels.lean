module

public import ANNSUedaBridge.FormalIVQuotientRows
public import ANNSUedaBridge.FormalClosedAdic

/-! # ANNS IV.2.16. Stalkwise separation and the intrinsic comparison monomorphism -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Filter Topology
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open ANNS.ChapterIV.JetTopology
open FormalPrinciple.Change

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option Elab.async false

open Intrinsic JetStage
open FormalSpace.Completed ModuleTower Cartier.Pullback
open CategoryTheory.Limits
namespace FormalModules
variable {R : LocRingSpC} {M N P : Sh R} {x : R.space} {U V W : Opens R.space}
variable {n m : ℕ} {I J : Type} [Fintype I] [Fintype J]

open ClosedFormal.Adic

theorem adic_radical (R : LocRingSpC) (x : R.space) :
    (ideal R).atPoint x ≤ Ring.jacobson (LocalRing R x) := by
  rw [← Ideal.jacobson_bot,IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top]
  apply IsLocalRing.le_maximalIdeal
  exact (support R).ge (mem_univ x)

theorem all_zero (h : IsFormal R) (k : LocallyFinitelyGenerated M)
    (z : At M x) (e : ∀ n, atMap (projection M n) x z = 0) : z = 0 := by
  have := (proposition_2_15 h).2 x
  have := finite_stalk k x
  have u : z ∈ ⨅ i : ℕ, (ideal R).atPoint x ^ i • (⊤ : Submodule (LocalRing R x) (At M x)) := by
    rw [Submodule.mem_iInf]
    rintro (_|i)
    · rw [pow_zero,one_smul]
      exact Submodule.mem_top
    · exact (projection_zero h k i z).mp (e i)
  rw [Ideal.iInf_pow_smul_eq_bot_of_le_jacobson _ (adic_radical R x)] at u
  exact u

theorem all_eq (h : IsFormal R) (k : LocallyFinitelyGenerated M)
    {z w : At M x} (e : ∀ n, atMap (projection M n) x z = atMap (projection M n) x w) :
    z = w :=
  sub_eq_zero.mp (all_zero h k (z-w) fun n => by rw [map_sub,e n,sub_self])

/-- Only local finite generation is needed for the separated direction. -/
theorem mono_compare (h : IsFormal R) (k : LocallyFinitelyGenerated M) :
    Mono (compare (ideal R) M) := by
  apply (TensorStalk.mono_iff (X := R.space.toRingedSpace) _).mpr
  intro y z w e
  apply all_eq (x := y) h k
  intro n
  change TensorStalk.pointMap (X := R.space.toRingedSpace) y (Powers.proj (ideal R) M n) z =
    TensorStalk.pointMap (X := R.space.toRingedSpace) y (Powers.proj (ideal R) M n) w
  rw [← compare_proj,TensorStalk.pointMap_comp,TensorStalk.pointMap_comp,e]

end FormalModules

end ANNS.ChapterIV.SteinLimit
