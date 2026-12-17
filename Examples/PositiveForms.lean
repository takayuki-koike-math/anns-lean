import ANNS.ChapterIII.PositiveForms

open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent ANNS.ChapterIII.Bidegree
open ANNS.ChapterIII.NormalCoordinates ANNS.ChapterIII.OneOne
open TopologicalSpace MeasureTheory Filter
open scoped Topology Matrix Classical ComplexOrder

variable {n p q : ℕ} {Ω : Opens (H n)} {a : H n → Mat n} {x : H n}

example : IsCompl (T10 0) (T01 0) := formula_91 0

example (T : forms (Current Ω) n p q) :
    writeCoeffs (fun J : Positivity.Index p n ↦ fun K : Positivity.Index q n ↦
      readCoeff J K T.val) = T.val :=
  formula_93 T.property

example (hp : n < p) : forms (Scalar Ω) n p q = ⊥ :=
  forms_zero_of_large (Or.inl hp)

example {A : Mat n} (hA : A.IsHermitian) :
    barAlg n (ppForm singleRow A) = ppForm singleRow A :=
  (formula_95_real _).mpr hA

example {A : Mat n} (hA : A.PosSemidef) :
    StrongAt 1 (ppForm singleRow A) := strong_of_psd hA

example (hn : 1 ≤ n) {A : Mat n} (hA : A.IsHermitian) :
    SemipositiveAt (n-1) (ppForm singleRow A) ↔ A.PosSemidef :=
  lemma_1_7_iii hn hA

example (μ : Measure (H n)) [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (hn : 1 ≤ n) (hs : SmoothMatrix Ω a) (hp : ∀ y ∈ Ω, (a y).PosSemidef) :
    SemipositiveCurrent (Positivity.split hn) singleRow (regularMatrix μ Ω a) :=
  (regularCurrent_one μ hn hs fun y hy ↦ (hp y hy).isHermitian).mpr hp

example (ha : ∀ᶠ y in 𝓝 x, Smooth a y) (hr : RealNear a x) (hp : (a x).PosDef)
    (hc : extDeriv (form a) x = 0) :
    ∃ (L : H n ≃L[ℂ] H n) (B : Bilin n),
      SmoothNormalChart a (polynomial x L.toContinuousLinearMap B) :=
  (lemma_1_9_pullback ha hr hp).mpr hc

example (α : Field (Current Ω) n) :
    onCurrents Ω .anti (onCurrents Ω .anti α) = 0 :=
  (mini_exercise_1_10 Ω .anti).2.2 α

example (T : Current Ω) (φ : Test Ω) (i : Fin n) :
    partialOp (currentDirection Ω) .hol i T φ =
      -T (partialOp (TestOp Ω) .hol i φ) :=
  transposed .hol i T φ

example {A : Mat 2} (hA : A.PosDef) :
    riemannianVolume A = (2:ℂ)⁻¹ • ppForm singleRow A ^ 2 := by
  simpa [Nat.factorial] using remark_1_25_volume hA
