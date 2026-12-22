module

public import ANNS.ChapterIII.OhsawaLargeTrace

/-! # ANNS III.2.192. Local growth in a non-tangential or Levi-positive direction. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2150000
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
open Nemirovski
variable {Ω : Opens X} {ρ σ : X → ℝ} {y : X} {a : OpenPartialHomeomorph X (H n)}
local notation "∂₀" Ω:arg => frontier (Ω : Set X)
open Atlas Atlas.Pure
variable {j : OpenPartialHomeomorph X (H n)}
open Serre
local notation "𝒪ₚ" b:arg Ω:arg => Atlas.open_pure b Ω
variable {τ : ℝ}
open scoped Bundle InnerProductSpace
set_option synthInstance.maxSize 65536
open Bidegree.FiberHodge
variable {m : Fundamental.Metric b} {D : H n →ₗ[ℂ] ℂ}

theorem positive_combination {d l : ℝ} (h : 0 < d ∨ 0 < l) :
    ∃ r : ℝ, 0 < l + r * d := by
  rcases h with u|u
  · refine ⟨(|l|+1)/d,?_⟩
    rw [div_mul_cancel₀ _ u.ne']
    linarith [neg_le_abs l]
  exact ⟨0,by simpa using u⟩

theorem large_near {F U L T : X → ℝ}
    (z : F x = 0) (f : ContinuousAt F x) (u : ContinuousAt U x)
    (l : ContinuousAt L x) (s : ContinuousAt T x)
    (p : ∀ x, 0 ≤ U x) (e : 0 < U x ∨ 0 < L x) :
    ∀ᶠ y in 𝓝 x, Thin (F y) → T y < alpha (F y)*L y + beta (F y)*U y := by
  obtain ⟨r,w⟩ := positive_combination e
  obtain ⟨a,q,i⟩ := exists_between w
  have h : ∀ᶠ t in 𝓝 (F x), t < 0 → r < alpha t ∧ (T x + 1) / a < alpha t := by
    rw [z]
    exact eventually_nhdsWithin_iff.mp ((alpha_limit.eventually
      (eventually_gt_atTop r)).and (alpha_limit.eventually (eventually_gt_atTop _)))
  filter_upwards [f.eventually h,(l.add (continuousAt_const.mul u)).eventually (lt_mem_nhds i),
    s.eventually (gt_mem_nhds (lt_add_one (T x)))] with y hy v t m
  obtain ⟨b,c⟩ := hy m.1
  have g := alpha_pos m
  have j : alpha (F y) * r ≤ beta (F y) := by
    refine (mul_le_mul_of_nonneg_left b.le g.le).trans ?_
    rw [← sq]
    exact
      ((le_add_of_nonneg_right (by positivity)).trans (beta_lower m))
  have h' := (div_lt_iff₀ q).mp c
  have v' : a < L y + r * U y := v
  linarith only [t,h',mul_lt_mul_of_pos_left v' g,mul_le_mul_of_nonneg_right j (p y)]

theorem direction_large (d : Near ⊤ f z) (e : f z = 0)
    {P : H n → OneOne.Mat n} (s : NormalCoordinates.Smooth P z)
    (h : del f z v ≠ 0 ∨ 0 < Q (Strict.matrix f z) v) (τ : ℝ) :
    ∀ᶠ p in 𝓝 (z,v), Thin (f p.1) →
      τ * Q (P p.1) p.2 < Q (Strict.matrix (profile ∘ f) p.1) p.2 := by
  have a := d.self_of_nhds
  have r : 0 < ‖del f z v‖^2 ∨ 0 < Q (Strict.matrix f z) v :=
    h.imp_left fun j => sq_pos_of_ne_zero (norm_ne_zero_iff.mpr j)
  have l := large_near (x:=(z,v)) (F:=fun p => f p.1)
    (U:=fun p => ‖del f p.1 p.2‖^2) (L:=fun p => Q (Strict.matrix f p.1) p.2)
    (T:=fun p => τ * Q (P p.1) p.2) e (a.continuousAt.comp continuousAt_fst)
    ((del_joint a v).continuousAt.norm.pow 2) (levi_smooth a v).continuousAt
    (continuousAt_const.mul (Q_smooth s v).continuousAt) (fun _ => sq_nonneg _) r
  filter_upwards [l,(continuousAt_fst (p:=(z,v))).eventually d] with p t k w
  rw [Q_226 (ContDiffAt.of_le (show ContDiffAt ℝ ∞ f p.1 from k) (by simp)) w]
  exact t w

end ANNS.ChapterIII.Ohsawa.Hartogs
