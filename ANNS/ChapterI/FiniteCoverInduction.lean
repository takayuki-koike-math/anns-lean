module

public import Mathlib.Data.Finset.Lattice.Fold

/-! # Finite-cover induction from binary Mayer-Vietoris closure

A property containing the empty open and closed under a binary union whenever
it holds on the intersection holds on every finite union whose nonempty
finite intersections have the property. The statement is distributive-lattice
general, so it can also be reused for later sheaf comparisons.
-/

@[expose] public section

namespace ANNS.FiniteCoverInduction

variable {L κ : Type*} [DistribLattice L] [OrderBot L] [OrderTop L]

theorem finite_union (P : L → Prop) (hbot : P ⊥)
    (hunion : ∀ U V,P U → P V → P (U ⊓ V) → P (U ⊔ V))
    (s : Finset κ) (U : κ → L)
    (hgood : ∀ t : Finset κ,t.Nonempty → t ⊆ s → P (t.inf U)) : P (s.sup U) := by
  classical
  induction s using Finset.induction_on generalizing U with
  | empty => simpa only [Finset.sup_empty] using hbot
  | @insert i s hi ih =>
    rw [Finset.sup_insert]
    apply hunion
    · have h := hgood {i} (Finset.singleton_nonempty i)
        (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self i s))
      simpa only [Finset.inf_singleton] using h
    · exact ih U (fun t ht hts ↦ hgood t ht (hts.trans (Finset.subset_insert i s)))
    · rw [Finset.sup_inf_distrib_left]
      apply ih
      intro t ht hts
      have he : t.inf (fun j ↦ U i ⊓ U j)=U i ⊓ t.inf U := by
        change t.inf ((fun _ ↦ U i) ⊓ U)=_
        rw [Finset.inf_inf,Finset.inf_const ht]
      rw [he]
      have h := hgood (insert i t) (Finset.insert_nonempty i t)
        (Finset.insert_subset_insert i hts)
      simpa only [Finset.inf_insert] using h

end ANNS.FiniteCoverInduction
