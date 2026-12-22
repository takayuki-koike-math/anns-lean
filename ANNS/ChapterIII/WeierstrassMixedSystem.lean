module

public import ANNS.ChapterIII.WeierstrassMixedAnalytic
public import ANNS.ChapterIII.WeierstrassPolynomialSigns

/-! # III.2.55 for arbitrary finite systems of mixed complex polynomials -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

open scoped Classical
open Set Topology Filter ANNS.SimplicialStars
open TopologicalSpace ANNS.ChapterII.Ringed
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.MixedPolynomialSystem
open ANNS.ChapterIII.ComplexTangent Triangulations


variable {X : Type} {k r m s : ℕ} {V : Opens (H k)}

theorem description (e : X → V) (P : Fin r → MvPolynomial (Fin k) ℂ) :
    PolyDescription (Subtype.val ∘ e) (e ⁻¹' common V P) := by
  apply PolyDescription.of_zeros
    (g := fun j (x : H k) => Complex.normSq (MvPolynomial.aeval x (P j)))
    (fun j => (polynomial (P j)).normSq)
  intro x
  simp only [mem_preimage,common,mem_ofPred_eq,Function.comp_apply,Complex.normSq_eq_zero]

theorem intersection {R : LocRingSpC} {A B : Set R.space} (ha : AnalyticSubset R A) :
    (vanishing R A).j '' ((vanishing R A).j ⁻¹' B) = A ∩ B := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨(support_vanishing ha).le y.property,hy⟩
  rintro ⟨hx,hy⟩
  exact ⟨⟨x,(support_vanishing ha).ge hx⟩,hy,rfl⟩

/-- Different cuts may have different numbers of equations. The
ambient space may be singular or nonreduced. -/
theorem closed_system {U : Fin s → MvPolynomial (Fin k) ℂ}
    (J : DefiningIdeal (Atlas.domain V).object) (hj : J.IsCoherent)
    (hs : J.support = common V U) (P : Fin r → MvPolynomial (Fin k) ℂ)
    {d : Fin m → ℕ} (Q : ∀ j, Fin (d j) → MvPolynomial (Fin k) ℂ) :
    let A := J.j ⁻¹' common V P
    let K := vanishing J.object A
    IsComplexSpace J.object ∧ AnalyticSubset J.object A ∧
    (∀ j, AnalyticSubset K.object (K.j ⁻¹' (J.j ⁻¹' common V (Q j)))) ∧
    Triangulates A (fun j => K.j '' (K.j ⁻¹' (J.j ⁻¹' common V (Q j)))) := by
  let A := J.j ⁻¹' common V P
  let K := vanishing J.object A
  have h := J.closed_space (example_2_31_i (Atlas.domain V).manifold) hj.1
  have ha : AnalyticSubset J.object A :=
    analytic_preimage (analytic_common V P) J.inclusionMap
  have hb (j) : AnalyticSubset K.object (K.j ⁻¹' (J.j ⁻¹' common V (Q j))) :=
    analytic_preimage (analytic_preimage (analytic_common V (Q j)) J.inclusionMap) K.inclusionMap
  refine ⟨h,ha,hb,theorem_2_55_polynomial_signs h ha hb V.isOpen J.inclusion_closed ?_
    (description J.j P) ?_⟩
  · rw [J.inclusion_range,hs]
    exact description (V := V) id U
  intro j
  rw [intersection ha]
  exact (description J.j P).inter (description J.j (Q j))

theorem theorem_2_55 (V : Opens (H k)) (P : Fin r → MvPolynomial (Fin k) ℂ)
    {d : Fin m → ℕ} (Q : ∀ j, Fin (d j) → MvPolynomial (Fin k) ℂ) :
    let K := vanishing (Atlas.domain V).object (common V P)
    AnalyticSubset (Atlas.domain V).object (common V P) ∧
    (∀ j, AnalyticSubset K.object (K.j ⁻¹' common V (Q j))) ∧
    Triangulates (common V P) (fun j => K.j '' (K.j ⁻¹' common V (Q j))) := by
  let K := vanishing (Atlas.domain V).object (common V P)
  have h := example_2_31_i (Atlas.domain V).manifold
  have ha := analytic_common V P
  have hb (j) : AnalyticSubset K.object (K.j ⁻¹' common V (Q j)) :=
    analytic_preimage (analytic_common V (Q j)) K.inclusionMap
  refine ⟨ha,hb,theorem_2_55_polynomial_signs h ha hb V.isOpen
    (e := (id : V → V)) IsClosedEmbedding.id ?_ (description (V := V) id P) ?_⟩
  · rw [range_id]
    exact PolyDescription.univ _
  intro j
  rw [intersection ha]
  exact (description (V := V) id P).inter (description (V := V) id (Q j))

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.MixedPolynomialSystem
