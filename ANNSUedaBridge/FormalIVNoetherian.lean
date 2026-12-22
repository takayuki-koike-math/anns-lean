module

public import ANNSUedaBridge.FormalIVInitialForms
public import ANNSUedaBridge.FormalIVCoefficients

/-! # ANNS IV.2.14. Noetherianity by homogeneous generators and complete coefficient lifting -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

variable {R : Type*} [CommRing R] {I L : Ideal R}
variable {ι : Type*} [Fintype ι]

namespace Term
/-- Lift a relation in the associated graded ring and extract exactly its degree n. -/
theorem lift_initial (v : ι → Term I L) {d : ℕ} (hd : ∀ i, (v i).degree ≤ d)
    (t : Term I L) (ht : t.initial ∈ Ideal.span (range (fun i => (v i).initial))) :
    t.x ∈ I ^ (t.degree-d) * Ideal.span (range (fun i => (v i).x)) ⊔ I ^ (t.degree+1) := by
  let q : reesAlgebra I →+* Rees.gradedQuotient I := Ideal.Quotient.mk _
  obtain ⟨a,ha⟩ := Ideal.mem_span_range_iff_exists_fun.mp ht
  have hs : Surjective q := Ideal.Quotient.mk_surjective
  choose p hp using fun i => hs (a i)
  let P := ∑ i, p i * (v i).mon
  have hP : q (t.mon - P) = 0 := by
    simp only [P,map_sub,map_sum,map_mul,hp]
    exact sub_eq_zero.mpr ha.symm
  have herr := (Rees.gradedQuotient_relation I (t.mon - P)).mp
    (Ideal.Quotient.eq_zero_iff_mem.mp hP) t.degree
  change (t.mon.val - P.val).coeff t.degree ∈ _ at herr
  rw [Polynomial.coeff_sub, t.coeff_degree] at herr
  refine Submodule.mem_sup.mpr ⟨P.val.coeff t.degree,?_,_,herr,by abel⟩
  have hv : P.val = ∑ i, (p i * (v i).mon).val :=
    map_sum (reesAlgebra I).val (fun i => p i * (v i).mon) Finset.univ
  rw [hv,Polynomial.finsetSum_coeff]
  exact sum_mem fun i _ => (v i).coeff_multiple (p i)
    (Ideal.subset_span (show (v i).x ∈ range (fun j => (v j).x) from ⟨i,rfl⟩)) (hd i) _
end Term

/-- The complete ring is Noetherian once its first ideal is finitely generated and
its residue ring is Noetherian.  No Noetherian hypothesis is used on R. -/
theorem Filtration.noetherian (T : Filtration R) (pow : ∀ n, T.F n = I ^ n)
    (fg : I.FG) [IsNoetherianRing (R ⧸ I)] : IsNoetherianRing R := by
  refine ⟨fun L => ?_⟩
  obtain ⟨ι,hι,v,hv⟩ := Term.finite_initial fg L
  let N : Ideal R := Ideal.span (range (fun i => (v i).x))
  let d := Finset.univ.sup fun i => (v i).degree
  have hd (i : ι) : (v i).degree ≤ d :=
    Finset.le_sup (f := fun j => (v j).degree) (Finset.mem_univ i)
  have sub : N ≤ L := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    exact (v i).mem
  have gen : N.FG := Submodule.fg_span (finite_range _)
  have h : L ≤ N := by
    apply T.generate gen sub d
    intro n
    rw [pow,pow,pow]
    intro x hx
    let t : Term I L := ⟨n,x,hx.1,hx.2⟩
    exact Term.lift_initial v hd t (hv t)
  exact (le_antisymm sub h) ▸ gen

end ANNS.ChapterIV.SteinLimit
