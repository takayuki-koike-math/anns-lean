module

public import ANNS.ChapterIII.OhsawaDominates

/-! # ANNS III.2.192. The full local lower bound of (227) from oriented boundary germs. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2350000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Ohsawa.Hartogs

set_option maxRecDepth 4500
set_option backward.defeqAttrib.useBackward true
open ComplexTangent ComplexGeometry Filter Set Function
open OneOne Hypersurface Defining Jet Plurisubharmonic Plurisubharmonic.Chain
open HolBundle HolBundle.Presentation Hodge
open scoped ContDiff Manifold Topology ComplexOrder ComplexConjugate Matrix
variable {n : ℕ} {X : Type} [TopologicalSpace X] {A : Atlas X} {b : A.Pure n}
variable {G M N : OneOne.Mat n} (g : Fundamental.Metric b)
variable {x : X} {ψ φ : X → ℝ} {t q : ℝ} {K : Set X}
variable {f : H n → ℝ} {z v : H n} {r a c : ℝ}
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable {T : E → F} {L : E → ℝ} {w : E}

theorem local_227 {P : H n → OneOne.Mat n} (m : NormalCoordinates.Smooth P z)
    (b : (P z).PosDef) (d : Near ⊤ f z) (r : fderiv ℝ f z ≠ 0)
    (p : ∀ᶠ y in 𝓝 z, f y = 0 → TangentialNonnegative f y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in 𝓝 z, Thin (f y) →
      Dominates (P y) (Strict.matrix (profile ∘ f) y) (del (height ∘ f) y) C := by
  obtain ⟨c,j,u⟩ := uniform_loss d r p
  obtain ⟨a,e,k⟩ := metric_lower m b
  refine ⟨(c+c^2)*a,by positivity,?_⟩
  filter_upwards [d,u,k] with y dy ly ky h
  have dy' : ContDiffAt ℝ 2 f y := dy.of_le (by simp)
  refine dominates_unit (fun v hv => ?_)
  rw [del_height dy' h,← mul_assoc (4 : ℝ)]
  exact estimate_227 dy' h j (ky v hv) (ly v hv h.1)

theorem interior_227 {P : H n → OneOne.Mat n} (m : NormalCoordinates.Smooth P z)
    (b : (P z).PosDef) (d : ContDiffAt ℝ ∞ f z)
    {u : H n → ℝ} (l : ContDiffAt ℝ ∞ u z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in 𝓝 z,
      Dominates (P y) (Strict.matrix f y) (del u y) C := by
  let T (p : H n × H n) := 4 * ‖del u p.1 p.2‖^2 - Q (Strict.matrix f p.1) p.2
  let R (a : ℝ) (p : H n × H n) := 0 < Q (P p.1) p.2 ∧ T p < a * Q (P p.1) p.2
  have i : ∀ a b : ℝ, 0 ≤ a → a ≤ b → ∀ t, R a t → R b t :=
    fun _ _ _ e _ h => ⟨h.1,h.2.trans_le (mul_le_mul_of_nonneg_right e h.1.le)⟩
  have k (v : H n) (h : v ∈ Metric.sphere (0:H n) 1) :
      ∃ a : ℝ, 0 ≤ a ∧ ∀ᶠ y in 𝓝 (z,v), R a y := by
    have p := Q_pos b (v:=v) (by intro e;simp [e] at h)
    let a := (|T (z,v)|+1) / Q (P z) v
    have j : T (z,v) < a * Q (P z) v := by
      unfold a
      rw [div_mul_cancel₀ _ p.ne']
      linarith [le_abs_self (T (z,v))]
    have q := (Q_smooth m v).continuousAt
    have e : ContinuousAt T (z,v) :=
      (continuousAt_const.mul ((del_joint l v).continuousAt.norm.pow 2)).sub
        (levi_smooth d v).continuousAt
    exact ⟨a,by unfold a;positivity,
      (q.eventually (lt_mem_nhds p)).and (e.eventually_lt (continuousAt_const.mul q) j)⟩
  obtain ⟨a,pa,t⟩ := uniform_tube (x:=z) (isCompact_sphere (0:H n) 1) i k
  refine ⟨a,pa,?_⟩
  filter_upwards [t] with y hy
  refine dominates_unit (fun v hv => ?_)
  have e := (hy v (by simpa [Metric.mem_sphere] using hv)).2
  simp only [T] at e
  linarith

end ANNS.ChapterIII.Ohsawa.Hartogs
