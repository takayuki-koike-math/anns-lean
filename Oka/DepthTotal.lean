module

public import Oka.DepthCodimension
public import Oka.LocalBaseParameters

/-! A flat local family with parameter systems on the base and closed fibre has a concatenated system of parameters. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Depth
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 198000
open RingTheory Sequence IsLocalRing
open scoped ENat
variable {R : Type} [CommRing R]
variable {M N V L : Type} [AddCommGroup M] [Module R M]
variable [AddCommGroup N] [Module R N]
variable [AddCommGroup V] [Module R V]
variable [AddCommGroup L] [Module R L]
variable {p q I : Ideal R} {n k d : ℕ} {x : R} {l : List R}
variable {f : M →ₗ[R] N} {g : N →ₗ[R] L}
variable {B : Type} [CommRing B] [Algebra R B] {J : Ideal B}
open scoped TensorProduct
variable {A : Type} [CommRing A] [Algebra A R]
variable [IsLocalRing A] [IsLocalRing R] [IsLocalRing B] [Module.Flat A R]

omit [IsLocalRing R] [IsLocalRing B] in
theorem quotient_sequence (u : Function.Surjective (algebraMap R B))
    (h : IsWeaklyRegular B (l.map (algebraMap R B))) :
    IsWeaklyRegular (R ⧸ (RingHom.ker (algebraMap R B) • (⊤ : Submodule R R))) l := by
  change IsWeaklyRegular (R ⧸ (RingHom.ker (algebraMap R B) * ⊤ : Ideal R)) l
  rw [Ideal.mul_top]
  let e := RingHom.quotientKerEquivOfSurjective u
  refine (LocalBase.transfer (algebraMap R B) e.toAddEquiv ?_ l).mpr h
  intro r v
  change e ((Ideal.Quotient.mk _ r) * v) = algebraMap R B r * e v
  rw [map_mul]
  rfl

theorem maximal_lift (u : Function.Surjective (algebraMap R B))
    (h : Ideal.ofList (l.map (algebraMap R B)) = maximalIdeal B) :
    RingHom.ker (algebraMap R B) ⊔ Ideal.ofList l = maximalIdeal R := by
  have b : RingHom.ker (algebraMap R B) ≤ maximalIdeal R :=
    le_maximalIdeal (RingHom.ker_ne_top _)
  rw [← Ideal.map_ofList,← map_maximalIdeal_of_surjective _ u] at h
  have e := congrArg (Ideal.comap (algebraMap R B)) h
  rw [Ideal.comap_map_of_surjective _ u,Ideal.comap_map_of_surjective _ u] at e
  change Ideal.ofList l ⊔ RingHom.ker (algebraMap R B) =
    maximalIdeal R ⊔ RingHom.ker (algebraMap R B) at e
  rw [sup_comm, e, sup_eq_left.mpr b]

theorem ClosedFibre.total (c : ClosedFibre A R B n) (t : HasParameters A k) :
    HasParameters R (k+n) := by
  obtain ⟨s,rfl,a,e⟩ := t
  obtain ⟨l,rfl,b,w⟩ := c.parameters
  obtain ⟨v,rfl⟩ := c.onto.list_map l
  have d : Ideal.ofList (s.map (algebraMap A R)) = RingHom.ker (algebraMap R B) := by
    rw [← Ideal.map_ofList,e,c.ker]
  refine ⟨s.map (algebraMap A R) ++ v,by rw [List.length_append,List.length_map,List.length_map],?_,?_⟩
  · rw [isWeaklyRegular_append_iff,d]
    refine ⟨?_,quotient_sequence c.onto b⟩
    exact (LocalBase.transfer (algebraMap A R) (AddEquiv.refl R)
      (fun r y => Algebra.smul_def r y) s).mp (flat_through s.length s le_rfl a)
  rw [Ideal.ofList_append,d]
  exact maximal_lift c.onto w
end Oka.Grauert.Depth
