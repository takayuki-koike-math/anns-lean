module

public import ANNS.ChapterI.ReesModules

/-! # ANNS IV.2.14. Finite initial forms over the zeroth layer -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

universe u
variable {R : Type u} [CommRing R] {I L : Ideal R}

/-- An element of the ideal L equipped with an order at which we take its initial form.
The same element may be used at several orders, including an order at which it dies. -/
structure Term (I L : Ideal R) where
  degree : ℕ
  x : R
  mem : x ∈ L
  pow : x ∈ I ^ degree

namespace Term
def mon (t : Term I L) : reesAlgebra I :=
  Rees.homogeneous I t.degree ⟨t.x,t.pow⟩

def initial (t : Term I L) : Rees.gradedQuotient I :=
  Ideal.Quotient.mk _ t.mon

theorem coeff_degree (t : Term I L) : t.mon.val.coeff t.degree = t.x := by
  change (Polynomial.monomial t.degree t.x).coeff t.degree = _
  simp

/-- Taking the degree n component of a multiple of a chosen initial form
costs at most the degree bound d in the order of the coefficient. -/
theorem coeff_multiple (t : Term I L) (p : reesAlgebra I) {N : Ideal R}
    (ht : t.x ∈ N) {d : ℕ} (hd : t.degree ≤ d) (n : ℕ) :
    (p * t.mon).val.coeff n ∈ I ^ (n-d) * N := by
  change (p.val * Polynomial.monomial t.degree t.x).coeff n ∈ _
  rw [← Polynomial.C_mul_X_pow_eq_monomial, ← mul_assoc,
    Polynomial.coeff_mul_X_pow',Polynomial.coeff_mul_C]
  split
  · exact Ideal.mul_mem_mul (Ideal.pow_le_pow_right (Nat.sub_le_sub_left hd n) (p.property _)) ht
  · exact (I ^ (n-d) * N).zero_mem

theorem finite_initial [IsNoetherianRing (R ⧸ I)] (fg : I.FG) (L : Ideal R) :
    ∃ (ι : Type u) (_ : Fintype ι) (v : ι → Term I L),
      ∀ t : Term I L, t.initial ∈ Ideal.span (range (fun i => (v i).initial)) := by
  let _ : IsNoetherianRing (Rees.gradedQuotient I) :=
    isNoetherianRing_reesAlgebra_quotient fg
  let S := range (initial (I := I) (L := L))
  obtain ⟨s,hs,hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset
    (R := Rees.gradedQuotient I) S).mp (IsNoetherian.noetherian _)
  have he : ∀ a : ↥s, ∃ t : Term I L, t.initial = a.val := fun a => hs a.property
  choose v hv using he
  refine ⟨↥s,inferInstance,v,fun t => ?_⟩
  have hr : range (fun i => (v i).initial) = (s : Set _) := by
    ext a
    refine ⟨?_,fun ha => ⟨⟨a,ha⟩,hv _⟩⟩
    rintro ⟨i,rfl⟩
    exact (congrArg (· ∈ (s : Set _)) (hv i)).mpr i.property
  rw [hr,Ideal.span,← hspan]
  exact Submodule.subset_span (show t.initial ∈ S from ⟨t,rfl⟩)

end Term

end ANNS.ChapterIV.SteinLimit
