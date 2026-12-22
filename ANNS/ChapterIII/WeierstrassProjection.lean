module

public import ANNS.ChapterI.RootContinuity

/-! # Projection of a family of monic complex polynomials

Over ordered roots, meeting a prescribed set is the union of the tests
at the individual roots. This finite union preserves both openness and
closedness. The proper surjection of I.1.3 allows these tests to descend
to coefficient space, even after taking a product with the base.
-/

@[expose] public section
noncomputable section

open ANNS.RootContinuity Polynomial Set Topology

namespace ANNS.ChapterIII.Triangulations.WeierstrassLift

variable {Y : Type} {n : ℕ}

def locus (a : Y → Fin n → ℂ) : Set (Y × ℂ) :=
  {p | (coefficientPolynomial (a p.1)).val.eval p.2 = 0}

def proj (a : Y → Fin n → ℂ) (x : locus a) : Y := x.val.1

theorem eval_coefficients_zero (z : Fin n → ℂ) (w : ℂ) :
    (coefficientPolynomial (coefficients z)).val.eval w = 0 ↔ ∃ i, w = z i := by
  rw [coefficientPolynomial_coefficients]
  simp [rootPolynomial,Polynomial.eval_prod,Finset.prod_eq_zero_iff,sub_eq_zero]

theorem finite (a : Y → Fin n → ℂ) (y : Y) : ((proj a) ⁻¹' {y}).Finite := by
  obtain ⟨z,hz⟩ := coefficients_surjective (a y)
  have h : (range (fun i => (y,z i))).Finite := finite_range _
  refine (h.preimage (f := (Subtype.val : locus a → Y × ℂ)) Subtype.val_injective.injOn).subset ?_
  rintro ⟨⟨u,w⟩,hw⟩ hu
  change u = y at hu
  subst u
  change (coefficientPolynomial (a y)).val.eval w = 0 at hw
  rw [← hz,eval_coefficients_zero] at hw
  obtain ⟨i,rfl⟩ := hw
  exact ⟨i,rfl⟩

/-- Parameters for which some root meets the prescribed set. -/
def rootHit (n : ℕ) (A : Set (Y × ℂ)) : Set (Y × (Fin n → ℂ)) :=
  {u | ∃ w, (u.1,w) ∈ A ∧ (coefficientPolynomial u.2).val.eval w = 0}

theorem image_proj (a : Y → Fin n → ℂ) (A : Set (Y × ℂ)) :
    proj a '' ((Subtype.val : locus a → Y × ℂ) ⁻¹' A) =
      (fun y => (y,a y)) ⁻¹' rootHit n A := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x.val.2,hx,x.property⟩
  rintro ⟨w,hw,he⟩
  exact ⟨⟨(y,w),he⟩,hw,rfl⟩

theorem rootHit_preimage (n : ℕ) (A : Set (Y × ℂ)) :
    Prod.map (id : Y → Y) coefficients ⁻¹' rootHit n A =
      ⋃ i : Fin n, (fun u : Y × (Fin n → ℂ) => (u.1,u.2 i)) ⁻¹' A := by
  ext u
  change (∃ w, (u.1,w) ∈ A ∧ (coefficientPolynomial (coefficients u.2)).val.eval w = 0) ↔ _
  constructor
  · rintro ⟨w,hw,he⟩
    obtain ⟨i,rfl⟩ := (eval_coefficients_zero _ _).mp he
    exact mem_iUnion.mpr ⟨i,hw⟩
  intro hu
  obtain ⟨i,hi⟩ := mem_iUnion.mp hu
  exact ⟨u.2 i,hi,(eval_coefficients_zero _ _).mpr ⟨i,rfl⟩⟩

variable [TopologicalSpace Y] {a : Y → Fin n → ℂ}

theorem coefficient_quotient (Y : Type) [TopologicalSpace Y] (n : ℕ) :
    IsQuotientMap (Prod.map (id : Y → Y) (coefficients (n := n))) := by
  have h : IsProperMap (Prod.map (id : Y → Y) (coefficients (n := n))) :=
    isProperMap_id.prodMap coefficients_proper
  apply h.isClosedMap.isQuotientMap h.continuous
  rintro ⟨y,b⟩
  obtain ⟨z,rfl⟩ := coefficients_surjective b
  exact ⟨(y,z),rfl⟩

theorem closed_locus (ha : Continuous a) : IsClosed (locus a) := by
  let D := {u : ℂ × (Fin n → ℂ) | (coefficientPolynomial u.2).val.eval u.1 = 0}
  have hD : IsClosed D := by
    apply (coefficient_quotient ℂ n).isCoinducing.isClosed_preimage.mp
    have he : Prod.map (id : ℂ → ℂ) coefficients ⁻¹' D =
        ⋃ i : Fin n, {u : ℂ × (Fin n → ℂ) | u.1 = u.2 i} := by
      ext u
      rw [mem_iUnion]
      exact eval_coefficients_zero u.2 u.1
    rw [he]
    exact isClosed_iUnion_of_finite fun i =>
      isClosed_eq continuous_fst ((continuous_apply i).comp continuous_snd)
  have pull : Continuous (fun u : Y × ℂ => (u.2,a u.1)) :=
    continuous_snd.prodMk (ha.comp continuous_fst)
  exact hD.preimage pull

theorem isOpenMap (ha : Continuous a) : IsOpenMap (proj a) := by
  intro S hS
  obtain ⟨A,hA,rfl⟩ := isOpen_induced_iff.mp hS
  rw [image_proj]
  have hit : IsOpen (rootHit n A) := by
    apply (coefficient_quotient Y n).isCoinducing.isOpen_preimage.mp
    rw [rootHit_preimage]
    exact isOpen_iUnion fun i =>
      hA.preimage (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd))
  exact hit.preimage (continuous_id.prodMk ha)

theorem proper (ha : Continuous a) : IsProperMap (proj a) := by
  refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    ⟨continuous_fst.comp continuous_subtypeVal,?_,fun y => (finite a y).isCompact⟩
  intro S hS
  obtain ⟨A,hA,rfl⟩ := isClosed_induced_iff.mp hS
  rw [image_proj]
  have hit : IsClosed (rootHit n A) := by
    apply (coefficient_quotient Y n).isCoinducing.isClosed_preimage.mp
    rw [rootHit_preimage]
    exact isClosed_iUnion_of_finite fun i =>
      hA.preimage (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd))
  exact hit.preimage (continuous_id.prodMk ha)

end ANNS.ChapterIII.Triangulations.WeierstrassLift
