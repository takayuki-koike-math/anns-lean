import ANNS.ChapterIII.CoordinateInvariance

open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open TopologicalSpace Set Filter
open scoped Topology ContDiff Matrix ComplexOrder

noncomputable section

variable {n m p q : ℕ} {U V : Opens (H n)} {F G : H n → H n}
    {x : H n} {ρ : H n → ℝ}

section Forms
open Bidegree

example {W : Opens (H m)} {P : H n → H m} (h : Substitution P U W)
    (α : Bidegree.Field (Scalar W) m) :
    h.pullForm (onForms W .anti α) = onForms U .anti (h.pullForm α) :=
  h.formula_125 .anti α

example (h : Biholomorphic F G U V) (α : Bidegree.Field (Scalar V) n) :
    (from_chart h).pullForm α ∈ forms (Scalar U) n p q ↔ α ∈ forms (Scalar V) n p q :=
  pullForm_iff h α p q

example (h : Biholomorphic F G U V) (T : Bidegree.Field (Current V) n)
    (η : Bidegree.Field (Test U) n) :
    action U (pullCurrent h T) η = action V T (pullTest h.symm η) :=
  pullCurrent_action h T η

example (h : Biholomorphic F G U V) (T : Bidegree.Field (Current V) n) :
    pullCurrent h (onCurrents V .hol T) = onCurrents U .hol (pullCurrent h T) :=
  formula_125_currents h .hol T

example (W : Opens (H 0)) (T : Bidegree.Field (Current W) 0) :
    let h : Biholomorphic (id : H 0 → H 0) (id : H 0 → H 0) (W : Set _) (W : Set _) := Biholomorphic.refl W.isOpen
    pullCurrent (U := W) (V := W) h (pullCurrent (U := W) (V := W) h.symm T) = T :=
  pullCurrent_cancel (U := W) (V := W) (Biholomorphic.refl W.isOpen) T

example (h : Biholomorphic F G U V) (T : Coeffs V p) (b : Fin p ⊕ Fin q ≃ Fin n) :
    SemipositiveCurrent b Positivity.selector (pullCoeffs h T) ↔
      SemipositiveCurrent b Positivity.selector T :=
  pullCoeffs_semipositive b h T

end Forms

section Metric
open NormalCoordinates OneOne

example (h : Biholomorphic F G U V) (hx : x ∈ U) (a : H n → Mat n) (ha : (a (F x)).PosDef) :
    (pullMetric a F x).PosDef :=
  (metric_invariants ha.isHermitian h hx).posDef_iff.mpr ha

example (h : Biholomorphic F G U V) (hx : x ∈ U) (a : H n → Mat n) (ha : Smooth a (F x)) :
    extDeriv (form (pullMetric a F)) x = 0 ↔ extDeriv (form a) (F x) = 0 :=
  closed_pull_iff ha h hx

example (A : Mat n) (P : Mat n) (ha : A.IsHermitian) (hp : P.det ≠ 0) :
    Hypersurface.inertia (Pᵀ * A * P.map star) = Hypersurface.inertia A := by
  rw [← OneOne.pull_eq]
  exact Sylvester.inertia_pull ha hp

example (P : H n → H m) (u : H m → ℂ) (hp : AnalyticAt ℂ P x)
    (hu : ContDiffAt ℝ 2 u (P x)) :
    Levi.hessian (u ∘ P) x = OneOne.pull (Levi.hessian u (P x)) (Jacobian.hol P x) :=
  Levi.formula_127 hu hp

end Metric

section Boundary
open Hypersurface Defining

example (h : Biholomorphic F G U V) (hx : x ∈ U) {M : Set (H n)}
    (hr : Defines M 2 ρ (F x)) :
    Defines ((U : Set (H n)) ∩ F ⁻¹' M) 2 (ρ ∘ F) x :=
  defining_pull hr h hx

example (h : Biholomorphic F G U V) (hx : x ∈ U) {M : Set (H n)} {σ : H n → ℝ}
    (hr : Defines M 2 ρ (F x)) (hs : Defines ((U : Set (H n)) ∩ F ⁻¹' M) 2 σ x)
    (hside : ∀ᶠ z in 𝓝 x, ρ (F z) < 0 ↔ σ z < 0)
    {W P : Rect n m} (hw : Frame (tangent σ x) W) (hp : Frame (tangent ρ (F x)) P) :
    inertia (gram σ x W.col) = inertia (gram ρ (F x) P.col) :=
  (chart_invariants hr h hx hs hw hp).2 hside

example (h : Biholomorphic F G U V) (M : Set (H n)) (hm : M ⊆ V) :
    LeviFlat ((U : Set (H n)) ∩ F ⁻¹' M) ↔ LeviFlat M :=
  leviFlat_iff h hm

end Boundary
