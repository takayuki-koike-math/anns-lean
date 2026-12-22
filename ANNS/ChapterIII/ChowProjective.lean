module

public import ANNS.ChapterIII.ChowCone
public import ANNS.ChapterIII.ChowSeparation

/-! # III.2.172. Chow’s theorem for the complex projective space of ANNS -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.Chow

open Set Filter ComplexTangent
open ANNS.Projective ProjectiveAtlas
open scoped Topology LinearAlgebra.Projectivization
variable {n : ℕ} {A : Set (ℙ ℂ (H (n+1)))}

abbrev Form (n : ℕ) := MvPolynomial (Fin (n+1)) ℂ

/-- Zero set expressed in projective points. No arbitrary section of the quotient is chosen. -/
def zeros {r : ℕ} (P : Fin r → Form n) : Set (ℙ ℂ (H (n+1))) :=
  {p | ∃ (v : H (n+1)) (hv : v ≠ 0), p = Projectivization.mk ℂ v hv ∧
    ∀ i, MvPolynomial.eval v (P i) = 0}

/-- A single finite list of equations works for every representative of each point. -/
theorem coordinates (h : (standard n).AnalyticSubset A) :
    ∃ (r : ℕ) (P : Fin r → Form n), (∀ i, ∃ d, (P i).IsHomogeneous d) ∧
      ∀ (v : H (n+1)) (hv : v ≠ 0), Projectivization.mk ℂ v hv ∈ A ↔
        ∀ i, MvPolynomial.eval v (P i) = 0 := by
  let e := ContinuousLinearEquiv.refl ℂ (H (n+1))
  obtain ⟨t,ht,hv⟩ := algebraic (equations_at_zero e h) (fun _ hw z ↦ smul_cone e hw z)
  let u := Fintype.equivFin ↥t
  refine ⟨_,fun i ↦ (u.symm i).val,fun i ↦ ht _ (u.symm i).property,?_⟩
  intro v h0
  rw [← mem_cone e h0,hv]
  refine ⟨fun l i ↦ l _ (u.symm i).property,?_⟩
  intro l p hp
  simpa only [Equiv.symm_apply_apply] using l (u ⟨p,hp⟩)

theorem chow (h : (standard n).AnalyticSubset A) :
    ∃ (r : ℕ) (P : Fin r → Form n), (∀ i, ∃ d, (P i).IsHomogeneous d) ∧
      A = zeros P := by
  obtain ⟨r,P,d,e⟩ := coordinates h
  refine ⟨r,P,d,?_⟩
  ext p
  constructor
  · induction p using Projectivization.ind with
    | h v hv => exact fun k ↦ ⟨v,hv,rfl,(e v hv).mp k⟩
  · rintro ⟨v,hv,rfl,k⟩
    exact (e v hv).mpr k

/-- Same result starting with the locally ringed space definition of analytic subset. -/
theorem ringed (h : AnalyticGeometry.AnalyticSubset (standard n).object A) :
    ∃ (r : ℕ) (P : Fin r → Form n), (∀ i, ∃ d, (P i).IsHomogeneous d) ∧
      A = zeros P :=
  chow ((AnalyticGeometry.atlas_iff _).mp h)

end ANNS.ChapterIII.ComplexGeometry.Chow
