module

public import ANNS.ChapterIII.PerezContactMaximality
public import ANNS.ChapterIII.PerezApproximation

/-! # ANNS III.3.24. The maximal Siegel disc and its filled closure. -/

@[expose] public section
noncomputable section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical ENNReal
namespace ANNS.ChapterIII.Dynamics.Perez

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

variable {f h : OpenPartialHomeomorph ℂ ℂ} {U K V : Set ℂ} {θ R r s : ℝ}
    {φ H G : ℂ → ℂ} {x z w : ℂ}

open SiegelDisc

/-- The disc and the external angle are retained for use after taking
a subsequence in the proof of III.3.18. -/
structure QuadraticDisc (f : OpenPartialHomeomorph ℂ ℂ) (θ : ℝ) (U : Set ℂ)
    (φ : ℂ → ℂ) (R : ℝ) (K : Set ℂ) : Prop where
  quadratic : RealQuadratic θ
  admissible : Admissible f U
  derivative : deriv f 0 = multiplier θ
  disc : ContactDisc f θ U φ R
  maximal : Largest f (multiplier θ) U φ (ENNReal.ofReal R)
  contact : (closure (φ '' ball 0 R) ∩ frontier U).Nonempty
  filled_eq : K = fill (closure (φ '' ball 0 R))
  compactum : SiegelCompactum f K
  contained : K ⊆ closure U
  hits : (K ∩ frontier U).Nonempty
  angle : ExternalAngle f K θ

/-- Apply the angle comparison exactly once, to the maximal disc. -/
theorem quadratic_disc_of_comparison265 (cmp : Comparison265)
    (a : Admissible f U) (q : RealQuadratic θ) (d : deriv f 0 = multiplier θ) :
    ∃ φ R K, QuadraticDisc f θ U φ R K := by
  obtain ⟨φ,R,c,m⟩ := maximal_contact_disc a q d
  obtain ⟨k,b⟩ := c.filled a
  have ang := cmp a q.1 d c k
  have hit := c.contact a q d m ang
  obtain ⟨x,hx,hu⟩ := hit
  exact ⟨φ,R,_,q,a,d,c,m,⟨x,hx,hu⟩,rfl,k,b,⟨x,subset_fill hx,hu⟩,ang⟩

/-- III.3.24 with equation (265) as the sole comparison lemma. Boundary
contact holds already for the closure of the unfilled Siegel disc. -/
theorem proposition_3_24_of_comparison265 (cmp : Comparison265)
    (a : Admissible f U) (q : RealQuadratic θ) (d : deriv f 0 = multiplier θ) :
    ∃ φ R, ContactDisc f θ U φ R ∧ Largest f (multiplier θ) U φ (ENNReal.ofReal R) ∧
      (closure (φ '' ball 0 R) ∩ frontier U).Nonempty ∧
      SiegelCompactum f (fill (closure (φ '' ball 0 R))) ∧
      fill (closure (φ '' ball 0 R)) ⊆ closure U ∧
      (fill (closure (φ '' ball 0 R)) ∩ frontier U).Nonempty := by
  obtain ⟨φ,R,K,w⟩ := quadratic_disc_of_comparison265 cmp a q d
  exact ⟨φ,R,w.disc,w.maximal,w.contact,w.filled_eq ▸ w.compactum,
    w.filled_eq ▸ w.contained,w.filled_eq ▸ w.hits⟩

/-- Discharge the older `PerezApproximation` interface. -/
theorem quadratic_contact_of_comparison265 (cmp : Comparison265) (U : Set ℂ) :
    QuadraticContact U := by
  intro f θ a q d
  obtain ⟨_,_,K,w⟩ := quadratic_disc_of_comparison265 cmp a q d
  exact ⟨K,w.compactum,w.contained,w.hits⟩

end ANNS.ChapterIII.Dynamics.Perez
