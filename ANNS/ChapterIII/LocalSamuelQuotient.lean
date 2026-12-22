module

public import ANNS.ChapterIII.LocalSamuelFreeVariable

/-! # III.2.72. The Hilbert–Samuel function of a quotient from jet rows -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Adjusted

open Set IsLocalRing
open scoped Classical
variable {ι : Type} [Fintype ι] {A : Type} [CommRing A] [IsLocalRing A]
  [IsNoetherianRing A] {α : ℂ →+* A} (w : Axes α ι)

theorem all_indices (o : MonomialOrder ι) (s : Multiset ι) :
    s ∈ w.diagram o (⊤ : Ideal A) := by
  apply w.upper o ⊤ (Multiset.zero_le s)
  refine ⟨1,trivial,?_,?_⟩
  · rw [w.empty]
    exact fun h => (maximalIdeal.isMaximal A).ne_top ((Ideal.eq_top_iff_one _).mpr h)
  intro t ht
  have e := key_degree o ht
  rw [Multiset.card_zero] at e
  have z : t = 0 := Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero e)
  subst t
  exact (lt_irrefl _ ht).elim

theorem row_onto (o : MonomialOrder ι) (k : ℕ) : Function.Surjective (w.row k) := by
  intro b
  obtain ⟨a,_,e⟩ := w.interpolate o ⊤ k (fun s => b s.val)
  exact ⟨a,funext fun s => e ⟨s,all_indices w o s.val⟩⟩

/-- Jets of A modulo the ideal I. -/
def quotientJets (α : ℂ →+* A) (I : Ideal A) (k : ℕ) : ℕ :=
  letI := α.toAlgebra
  Module.finrank ℂ (A ⧸ (I ⊔ maximalIdeal A ^ (k+1)))

include w in
theorem quotient_rank (o : MonomialOrder ι) (I : Ideal A) (k : ℕ) :
    quotientJets α I k + profile α I k = Fintype.card (Cut ι k) := by
  let _ := α.toAlgebra
  let l : A →ₗ[ℂ] (Cut ι k → ℂ) :=
    { toFun := w.row k
      map_add' := w.row_add k
      map_smul' := w.row_scale k }
  let f := (w.rows I k).mkQ.comp l
  let J := I ⊔ maximalIdeal A ^ (k+1)
  let g := (Ideal.Quotient.mkₐ ℂ J).toLinearMap
  have fs : Function.Surjective f := (Submodule.mkQ_surjective _).comp (row_onto w o k)
  have gs : Function.Surjective g := Ideal.Quotient.mk_surjective
  have ker : g.ker = f.ker := by
    ext a
    change Ideal.Quotient.mk J a = 0 ↔ (w.rows I k).mkQ (l a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    refine Iff.trans ?_ (Submodule.Quotient.mk_eq_zero _).symm
    change a ∈ (I ⊔ maximalIdeal A ^ (k+1) : Ideal A) ↔ ∃ b ∈ I, l b = l a
    rw [Submodule.mem_sup]
    constructor
    · rintro ⟨b,hb,c,hc,rfl⟩
      have z : l c = 0 := (w.row_zero _).mpr hc
      exact ⟨b,hb,by rw [map_add,z,add_zero]⟩
    rintro ⟨b,hb,e⟩
    refine ⟨b,hb,a-b,(w.row_zero _).mp ?_,by abel⟩
    change l (a-b) = 0
    rw [map_sub,e,sub_self]
  have he : quotientJets α I k = Module.finrank ℂ ((Cut ι k → ℂ) ⧸ w.rows I k) := by
    unfold quotientJets
    rw [← (g.quotKerEquivOfSurjective gs).finrank_eq,ker,
      (f.quotKerEquivOfSurjective fs).finrank_eq]
  rw [he,← w.rank,(w.rows I k).finrank_quotient_add_finrank,Module.finrank_pi]

theorem quotient_diagram (o : MonomialOrder ι) (I : Ideal A) :
    quotientJets α I = quotientCounts (w.diagram o I) := by
  funext k
  have t := quotient_rank w o I k
  rw [w.profile_eq o I] at t
  unfold quotientCounts
  omega

/-- A free exponent has the expected effect on the actual quotient dimensions.
The geometric identification of a pullback diagram remains a separate step. -/
theorem quotient_free (o : MonomialOrder ι) (I : Ideal A) :
    quotientCounts (cylinder (w.diagram o I)) = cumul (quotientJets α I) := by
  rw [quotient_cylinder,quotient_diagram w o I]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Adjusted
