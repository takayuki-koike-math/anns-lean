module

public import Oka.NormalizeTransport

/-! A finite inclusion with a common denominator and integrally closed domain target identifies the integral closure. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Third


variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
variable [IsDomain S] [IsIntegrallyClosed S]
local notation "K" => FractionRing R
local notation "L" => FractionRing S
local notation "ι" => algebraMap R S

theorem birational_closure [Module.Finite R S] (h : Function.Injective (algebraMap R S))
    (d : ∃ r ∈ nonZeroDivisors R, ∀ x : S, ∃ b, x * ι r = ι b) :
    Nonempty (S ≃ₐ[R] Closure R) := by
  obtain ⟨e,he⟩ := Third.fraction_embedding h
    (fun {_} ht => nonZeroDivisors_le_comap_nonZeroDivisors_of_injective ι h ht) d
  apply Third.fraction_normalization e he
  intro x hx a b _ hxb
  let j : K →+* L := IsFractionRing.map h
  have u : (algebraMap S L).comp ι = j.comp (algebraMap R K) :=
    (IsLocalization.map_comp (S := K) (Q := L) (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective ι h)).symm
  have c (r : R) : j (algebraMap R K r) = algebraMap S L (ι r) := DFunLike.congr_fun u.symm r
  obtain ⟨z,hz⟩ := (isIntegrallyClosed_iff L).mp inferInstance
    (IsIntegral.map_of_comp_eq ι j u hx)
  refine ⟨z,IsFractionRing.injective S L ?_⟩
  rw [map_mul,hz,← c,← map_mul,hxb,c]
end Oka.Grauert.Normalize
