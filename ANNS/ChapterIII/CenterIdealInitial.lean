module

public import ANNS.ChapterIII.CenterIdealReduction

/-! # ANNS III.2.71–72. Base-point freeness of the initial forms in the normal directions -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1580000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.RegularCenter

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
open PointPrincipal IsLocalRing
open scoped nonZeroDivisors
variable {A B : Type} [CommRing A] [CommRing B] {P D : Ideal A} {m r n : ℕ}

open MvPolynomial
variable {ν : A →+* ℂ} {μ : B →+* ℂ} {s : Fin r → A}

/-- Initial forms along generators of a center, tested on nonzero normal
directions after taking residues. Coefficients are allowed to be germs. -/
def Initial (ν : A →+* ℂ) (D P : Ideal A) (m : ℕ) : Prop :=
  D ≤ P ^ m ∧ ∃ (r : ℕ) (s : Fin r → A), P = Ideal.span (range s) ∧
    ∀ w : Fin r → ℂ, w ≠ 0 → ∃ F : MvPolynomial (Fin r) A,
      F.IsHomogeneous m ∧ eval s F ∈ D ⊔ RingHom.ker ν * P ^ m ∧ eval₂ ν w F ≠ 0

theorem Initial.powers (ν : A →+* ℂ) (hd : D ≤ P ^ m) (hs : P = Ideal.span (range s))
    (hp : ∀ i, s i ^ m ∈ D ⊔ RingHom.ker ν * P ^ m) : Initial ν D P m := by
  refine ⟨hd,r,s,hs,fun w hw => ?_⟩
  obtain ⟨i,hi⟩ : ∃ i, w i ≠ 0 := not_forall.mp fun e => hw (funext e)
  refine ⟨X i ^ m,MvPolynomial.isHomogeneous_X_pow i m,?_,?_⟩
  · rw [map_pow,eval_X]
    exact hp i
  rw [eval₂_pow,eval₂_X]
  exact pow_ne_zero _ hi

theorem initial_value (f : A →+* B) (he : μ.comp f = ν)
    {F : MvPolynomial (Fin r) A} (hf : F.IsHomogeneous m) {t : B} {v : Fin r → B}
    (hv : f ∘ s = t • v) :
    ∃ u : B, f (eval s F) = t ^ m * u ∧ μ u = eval₂ ν (μ ∘ v) F := by
  refine ⟨eval v (MvPolynomial.map f F),?_,?_⟩
  · rw [map_eval,hv,(hf.map f).eval_smul]
  rw [MvPolynomial.eval_map,MvPolynomial.hom_eval₂,he]
  rfl

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.RegularCenter
