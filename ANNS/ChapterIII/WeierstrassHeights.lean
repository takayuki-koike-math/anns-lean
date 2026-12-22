module

public import ANNS.ChapterIII.WeierstrassMoments
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.List.Sort
public import Mathlib.Topology.Order.OrderClosed

/-! # Continuous ordered real parts of all complex roots

Order the tuples by real part only. Ties may leave several tuples in a
fiber of the coefficient map, but all such tuples have the same list of
real parts. Properness of the restricted map gives the quotient topology.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

open ANNS.RootContinuity Set Topology

namespace ANNS.ChapterIII.Triangulations.WeierstrassLift

variable {n : ℕ}

theorem permute_coefficients (z : Fin n → ℂ) (σ : Equiv.Perm (Fin n)) :
    coefficients (z ∘ σ) = coefficients z := by
  have he : rootPolynomial (z ∘ σ) = rootPolynomial z :=
    Equiv.prod_comp σ (fun i => Polynomial.X - Polynomial.C (z i))
  funext i
  exact congrArg (fun p : Polynomial ℂ => p.coeff i) he

/-- One choice of an ordered tuple. The choices within ties can be discontinuous. -/
def byHeight (a : Fin n → ℂ) : Fin n → ℂ :=
  roots a ∘ Tuple.sort (fun i => (roots a i).re)

theorem coefficients_byHeight (a : Fin n → ℂ) : coefficients (byHeight a) = a :=
  (permute_coefficients (roots a) (Tuple.sort (fun i => (roots a i).re))).trans
    (coefficients_roots a)

/-- All roots contribute their real parts with full multiplicities. -/
def heights (a : Fin n → ℂ) : Fin n → ℝ := fun i => (byHeight a i).re

theorem heights_monotone (a : Fin n → ℂ) : Monotone (heights a) :=
  Tuple.monotone_sort (fun i => (roots a i).re)

theorem heights_sorted (z : Fin n → ℂ) (h : Monotone (fun i => (z i).re)) :
    ∀ i, heights (coefficients z) i = (z i).re := by
  have hp := ((coefficients_eq_iff_perm (byHeight (coefficients z)) z).mp
    (coefficients_byHeight _)).map Complex.re
  simp only [List.map_ofFn] at hp
  have he := List.ofFn_inj.mp
    (hp.eq_of_sortedLE (heights_monotone (coefficients z)).sortedLE_ofFn h.sortedLE_ofFn)
  exact fun i => congrFun he i

theorem heights_perm (z : Fin n → ℂ) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, heights (coefficients z) i = (z (σ i)).re := by
  let σ := Tuple.sort (fun i => (z i).re)
  have h := heights_sorted (z ∘ σ) (Tuple.monotone_sort (fun i => (z i).re))
  rw [permute_coefficients] at h
  exact ⟨σ,h⟩

theorem heights_continuous (n : ℕ) : Continuous (heights (n := n)) := by
  let S := {z : Fin n → ℂ | Monotone (fun i => (z i).re)}
  have hs : IsClosed S :=
    isClosed_monotone.preimage
      (continuous_pi fun i => Complex.continuous_re.comp (continuous_apply i))
  let p : S → Fin n → ℂ := fun z => coefficients z.val
  have hproper : IsProperMap p :=
    coefficients_proper.comp hs.isClosedEmbedding_subtypeVal.isProperMap
  have hq : IsQuotientMap p :=
    hproper.isClosedMap.isQuotientMap hproper.continuous
      (fun a => ⟨⟨byHeight a,heights_monotone a⟩,coefficients_byHeight a⟩)
  apply hq.continuous_iff.mpr
  have he : heights ∘ p = (fun z : S => fun i => (z.val i).re) :=
    funext fun z => funext (heights_sorted z.val z.property)
  rw [he]
  exact continuous_pi fun i =>
    Complex.continuous_re.comp ((continuous_apply i).comp continuous_subtypeVal)

end ANNS.ChapterIII.Triangulations.WeierstrassLift
