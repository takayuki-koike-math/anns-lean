module

public import ANNS.ChapterIII.OhsawaUniformTube

/-! # ANNS III.2.192. A uniform quantitative extension of Levi semipositivity at the boundary. -/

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

def TangentialNonnegative (f : H n → ℝ) (z : H n) : Prop :=
  ∀ v ∈ tangent f z, 0 ≤ Hypersurface.form f z v v

theorem uniform_loss (d : Near ⊤ f z) (r : fderiv ℝ f z ≠ 0)
    (p : ∀ᶠ y in 𝓝 z, f y = 0 → TangentialNonnegative f y) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ y in 𝓝 z, ∀ v : H n, ‖v‖ = 1 → f y < 0 →
      -c * (-f y + ‖del f y v‖) ≤ Q (Strict.matrix f y) v := by
  let P := fun (a : ℝ) (q : H n × H n) =>
    -a * ‖constraint f q‖ ≤ Q (Strict.matrix f q.1) q.2
  have i : ∀ a b : ℝ, 0 ≤ a → a ≤ b → ∀ t, P a t → P b t :=
    fun _ _ _ e _ u => (mul_le_mul_of_nonneg_right (neg_le_neg e) (norm_nonneg _)).trans u
  have b (v : H n) :
      ∃ a : ℝ, 0 ≤ a ∧ ∀ᶠ y in 𝓝 (z,v), P a y := by
    refine lower_on_constraint (constraint_near d v)
      ((levi_smooth d.self_of_nhds v).of_le (by simp)) ?_
      (constraint_onto d.self_of_nhds r v)
    filter_upwards [(continuousAt_fst (p:=(z,v))).eventually (d.and p)] with y hy e
    have u : f y.1 = 0 := congrArg Prod.fst e
    have w : del f y.1 y.2 = 0 := congrArg Prod.snd e
    rw [Q_levi (hy.1.of_le (by simp))]
    exact (Complex.nonneg_iff.mp (hy.2 u y.2 w)).1
  obtain ⟨c,k,u⟩ := uniform_tube (x:=z) (isCompact_sphere (0:H n) 1) i
    (fun v _ => b v)
  refine ⟨c,k,?_⟩
  filter_upwards [u] with y hy v hv h
  refine le_trans (mul_le_mul_of_nonpos_left ?_ (neg_nonpos.mpr k))
    (hy v (by simpa [Metric.mem_sphere] using hv))
  rw [constraint,Prod.norm_def,Real.norm_eq_abs,abs_of_neg h]
  exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (neg_nonneg.mpr h.le))

theorem metric_lower {P : H n → OneOne.Mat n} (d : NormalCoordinates.Smooth P z)
    (r : (P z).PosDef) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ᶠ y in 𝓝 z, ∀ v : H n, ‖v‖ = 1 → 1 ≤ a * Q (P y) v := by
  let R := fun (a : ℝ) (q : H n × H n) => 0 < Q (P q.1) q.2 ∧ 1 < a * Q (P q.1) q.2
  have i : ∀ a b : ℝ, 0 ≤ a → a ≤ b → ∀ t, R a t → R b t :=
    fun _ _ _ e _ u => ⟨u.1,u.2.trans_le (mul_le_mul_of_nonneg_right e u.1.le)⟩
  have b (v : H n) (m : v ∈ Metric.sphere (0:H n) 1) :
      ∃ a : ℝ, 0 ≤ a ∧ ∀ᶠ y in 𝓝 (z,v), R a y := by
    have p := Q_pos r (v:=v) (by intro e; simp [e] at m)
    let a := 2 / Q (P z) v
    have l : 1 < a * Q (P z) v := by unfold a;rw [div_mul_cancel₀ _ p.ne'];norm_num
    have q := (Q_smooth d v).continuousAt
    exact ⟨a,by unfold a;positivity,
      (q.eventually (lt_mem_nhds p)).and ((continuousAt_const.mul q).eventually (lt_mem_nhds l))⟩
  obtain ⟨a,k,u⟩ := uniform_tube (x:=z) (isCompact_sphere (0:H n) 1) i b
  refine ⟨a,k,?_⟩
  filter_upwards [u] with y hy v hv
  exact (hy v (by simpa [Metric.mem_sphere] using hv)).2.le

end ANNS.ChapterIII.Ohsawa.Hartogs

