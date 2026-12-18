module

public import Oka.AnalyticDimensionIntegral

/-! The dimension of the union of two closed germs is the maximum of their dimensions. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticDimension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Second Third HolGerm
variable {V B : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [NormedAddCommGroup B] [NormedSpace ℂ B]
variable {Z S T : Set V} {a : V} {π : V → B} {f g : V → ℂ}

open scoped ENat

theorem quotient_le {R : Type*} [CommRing R] {I J : Ideal R} (h : I ≤ J) :
    ringKrullDim (R ⧸ J) ≤ ringKrullDim (R ⧸ I) :=
  ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective h)

theorem coheight_le {R : Type*} [CommRing R] {I J : Ideal R}
    (p : PrimeSpectrum.zeroLocus (I : Set R)) (h : J ≤ p.val.asIdeal) :
    (Order.coheight p : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ J) := by
  rw [Order.coheight_eq_krullDim_Ici,ringKrullDim_quotient]
  let f : Set.Ici p → PrimeSpectrum.zeroLocus (J : Set R) :=
    fun q => ⟨q.val.val,show J ≤ q.val.val.asIdeal from h.trans q.property⟩
  exact Order.krullDim_le_of_strictMono f (fun _ _ h => h)

theorem quotient_inf {R : Type*} [CommRing R] (I J : Ideal R) :
    ringKrullDim (R ⧸ (I ⊓ J)) = max (ringKrullDim (R ⧸ I)) (ringKrullDim (R ⧸ J)) := by
  refine le_antisymm ?_ (max_le (quotient_le inf_le_left) (quotient_le inf_le_right))
  rw [ringKrullDim_quotient,Order.krullDim_eq_iSup_coheight]
  refine iSup_le fun p => ?_
  have l : I ⊓ J ≤ p.val.asIdeal := p.property
  by_cases k : I ≤ p.val.asIdeal
  · exact (coheight_le p k).trans (le_max_left _ _)
  obtain ⟨x,m,n⟩ := Set.not_subset.mp (show ¬(I : Set R) ⊆ p.val.asIdeal from k)
  have t : J ≤ p.val.asIdeal := fun y hy =>
    (p.val.isPrime.mem_or_mem (l ⟨I.mul_mem_right y m,J.mul_mem_left x hy⟩)).resolve_left n
  exact (coheight_le p t).trans (le_max_right _ _)

def dim (Z : Set V) (a : V) := ringKrullDim (Third.LocalRing Z a)

theorem dim_congr (e : ∀ᶠ z in 𝓝 a, z ∈ Z ↔ z ∈ S) : dim Z a = dim S a :=
  ringKrullDim_eq_of_ringEquiv (Ideal.quotEquivOfEq (ideal_eq e))

theorem ideal_union (S T : Set V) (a : V) :
    Third.ideal (S ∪ T) a = Third.ideal S a ⊓ Third.ideal T a := by
  refine le_antisymm (le_inf (ideal_anti (Eventually.of_forall fun _ => Or.inl))
    (ideal_anti (Eventually.of_forall fun _ => Or.inr))) ?_
  intro s h
  obtain ⟨f,hf,rfl⟩ := exists_germAt_representative s a
  apply (mem_ideal hf).mpr
  filter_upwards [(mem_ideal hf).mp h.1,(mem_ideal hf).mp h.2] with x u v hx
  exact hx.elim u v

theorem dim_union (S T : Set V) (a : V) :
    dim (S ∪ T) a = max (dim S a) (dim T a) :=
  (ringKrullDim_eq_of_ringEquiv (Ideal.quotEquivOfEq (ideal_union S T a))).trans
    (quotient_inf _ _)
end Oka.Grauert.AnalyticDimension
