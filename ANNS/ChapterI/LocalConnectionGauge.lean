module

public import ANNS.ChapterI.LocalWeakFrameChange

/-! # Construct the transformed connection, then derive weak regularity

For a locally smooth frame matrix A and a pointwise left inverse B, the
new connection is `(A Gamma - dbar A) B`. Its gauge identity is proved,
not requested as an additional analytic input.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function MeasureTheory TemperedDistribution
open scoped ContDiff SchwartzMap

namespace ANNS.LocalCovariantDbar
open WeakWirtinger LocalWeakWirtinger

def transformedConnection {n r : ℕ} (A B Γ : Space n → Matrix (Fin r) (Fin r) ℂ)
    (j : Fin n) : Space n → Matrix (Fin r) (Fin r) ℂ :=
  fun x ↦ (A x*Γ x-coefficientDbar j A x)*B x

theorem transformedConnection_gauge {n r : ℕ} {Ω : Set (Space n)}
    (A B Γ : Space n → Matrix (Fin r) (Fin r) ℂ) (j : Fin n)
    (hBA : ∀ x ∈ Ω,B x*A x=1) {x : Space n} (hx : x ∈ Ω) :
    coefficientDbar j A x+transformedConnection A B Γ j x*A x=A x*Γ x := by
  rw [transformedConnection,Matrix.mul_assoc,hBA x hx,Matrix.mul_one]
  abel

theorem transformedConnection_continuous {n r : ℕ} {Ω : Set (Space n)} (hΩ : IsOpen Ω)
    (A B Γ : Space n → Matrix (Fin r) (Fin r) ℂ) (j : Fin n)
    (hA : ∀ a b,ContDiffOn ℝ ∞ (fun x ↦ A x a b) Ω)
    (hB : ∀ a b,ContinuousOn (fun x ↦ B x a b) Ω)
    (hΓ : ∀ a b,ContinuousOn (fun x ↦ Γ x a b) Ω) (a b : Fin r) :
    ContinuousOn (fun x ↦ transformedConnection A B Γ j x a b) Ω := by
  simp only [transformedConnection,Matrix.mul_apply,Matrix.sub_apply,coefficientDbar]
  apply continuousOn_finsetSum
  intro k _
  apply ContinuousOn.mul _ (hB k b)
  apply ContinuousOn.sub _ (dbar_contDiffOn hΩ (hA a k) j).continuousOn
  apply continuousOn_finsetSum
  intro l _
  exact (hA a l).continuousOn.mul (hΓ l k)

theorem weak_connection_transformed {n r : ℕ} {Ω : Set (Space n)} (hΩ : IsOpen Ω)
    (A B Γ : Space n → Matrix (Fin r) (Fin r) ℂ)
    (hA : ∀ a b,ContDiffOn ℝ ∞ (fun x ↦ A x a b) Ω)
    (hΓ : ∀ a b,ContinuousOn (fun x ↦ Γ x a b) Ω)
    (hBA : ∀ x ∈ Ω,B x*A x=1)
    (f h : Fin r → Space n → ℂ) (hf : ∀ a,LocalLp.On (f a) 2 volume Ω)
    (hh : ∀ a,LocalLp.On (h a) 2 volume Ω) (j : Fin n)
    (hw : HasDerivativeOn Ω Γ f h j) :
    HasDerivativeOn Ω (transformedConnection A B Γ j)
      (coefficientTerm A f) (coefficientTerm A h) j :=
  weak_connection_frame_change hΩ A Γ (transformedConnection A B Γ j) hA hΓ f h hf hh j
    (fun _ hx ↦ transformedConnection_gauge A B Γ j hBA hx) hw

theorem transformed_exists_h1_on {n r : ℕ} {Ω U : Set (Space n)}
    (hΩ : IsOpen Ω) (hU : MeasurableSet U) (hK : IsCompact (closure U)) (hUΩ : closure U ⊆ Ω)
    (A B : Space n → Matrix (Fin r) (Fin r) ℂ)
    (Γ : Fin n → Space n → Matrix (Fin r) (Fin r) ℂ)
    (hA : ∀ a b,ContDiffOn ℝ ∞ (fun x ↦ A x a b) Ω)
    (hB : ∀ a b,ContinuousOn (fun x ↦ B x a b) Ω)
    (hΓ : ∀ j a b,ContinuousOn (fun x ↦ Γ j x a b) Ω)
    (hBA : ∀ x ∈ Ω,B x*A x=1)
    (f : Fin r → Space n → ℂ) (h : Fin n → Fin r → Space n → ℂ)
    (hf : ∀ a,LocalLp.On (f a) 2 volume Ω) (hh : ∀ j a,LocalLp.On (h j a) 2 volume Ω)
    (hw : ∀ j,HasDerivativeOn Ω (Γ j) f (h j) j) (a : Fin r) :
    ∃ u : Lp ℂ 2 (volume : Measure (Space n)),
      MemSobolev 1 2 (Lp.toTemperedDistributionCLM ℂ volume 2 u) ∧
        (u : Space n → ℂ)=ᵐ[volume.restrict U] coefficientTerm A f a :=
  exists_h1_on hΩ hU hK hUΩ (fun j ↦ transformedConnection A B (Γ j) j)
    (coefficientTerm A f) (fun j ↦ coefficientTerm A (h j))
    (fun j ↦ transformedConnection_continuous hΩ A B (Γ j) j hA hB (hΓ j))
    (fun a ↦ LocalLp.on_matrix A f hΩ (fun a b ↦ (hA a b).continuousOn) hf a)
    (fun j a ↦ LocalLp.on_matrix A (h j) hΩ (fun a b ↦ (hA a b).continuousOn) (hh j) a)
    (fun j ↦ weak_connection_transformed hΩ A B (Γ j) hA (hΓ j) hBA f (h j) hf (hh j) j (hw j)) a

end ANNS.LocalCovariantDbar
