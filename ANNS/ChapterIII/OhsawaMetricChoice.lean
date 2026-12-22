module

public import ANNS.ChapterIII.OhsawaCompleteness

/-! # ANNS III.2.192. Choice of the constant in (227) and control of all negative eigenvalues. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2560000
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

def allowance (n : ℕ) : ℝ := 1/(8*((n:ℝ)+1))

theorem allowance_pos (n : ℕ) : 0 < allowance n := by unfold allowance; positivity

theorem allowance_total (n : ℕ) : (n:ℝ) * allowance n ≤ 1/8 := by
  rw [allowance,← mul_div_assoc,div_le_iff₀ (by positivity : 0 < 8*((n:ℝ)+1))]
  linarith

theorem large_scale (n : ℕ) (p : 0 ≤ c) :
    ∃ τ : ℝ, c+1 < τ ∧ c ≤ allowance n * (τ-c) := by
  have q := allowance_pos n
  have r := div_nonneg p q.le
  refine ⟨c+2+c/allowance n,by linarith,?_⟩
  rw [mul_comm,← div_le_iff₀ q]
  linarith

theorem boost_control (h : BarrierAt g φ ψ c x) (t : c ≤ allowance n * (τ-c)) (v : H n) :
    -allowance n * Q (boost g φ τ x) v ≤ Q (levi b φ x) v := by
  have q := Q_nonneg (g.property.1 x).posSemidef v
  have z : (τ-c)*Q (g.val x) v ≤ Q (boost g φ τ x) v :=
    (le_add_of_nonneg_right (by positivity)).trans (boost_lower g τ h v)
  have j : -c * Q (g.val x) v ≤ Q (levi b φ x) v :=
    (le_add_of_nonneg_right (by positivity)).trans (h v)
  linarith only [j,mul_le_mul_of_nonneg_left z (allowance_pos n).le,
    mul_le_mul_of_nonneg_right t q]

structure Adjusted [T2Space X] (g : Fundamental.Metric b) (φ ψ : X → ℝ)
    (τ : ℝ) (m : Fundamental.Metric b) : Prop where
  positive : 0 < τ
  formula : ∀ x, m.val x = τ • g.val x + levi b φ x
  complete : m.Complete
  kahler : m.Kahler
  dominates : HodgeVolume.Dominates m g
  lower : ∀ x v, -allowance n * Q (m.val x) v ≤ Q (levi b φ x) v
  radial : ∀ x v, Q (g.val x) v + 4*‖del (ψ ∘ (b.coord x).symm) (b.coord x x) v‖^2 ≤ Q (m.val x) v

theorem adjusted [T2Space X] (kg : g.Kahler) (d : A.RealCOn ∞ φ univ)
    (s : A.RealCOn ∞ ψ univ) (k : ∀ r : ℝ, IsCompact (closure {x | ψ x < r}))
    (p : 0 ≤ c) (h : ∀ x, BarrierAt g φ ψ c x) :
    ∃ τ m, Adjusted g φ ψ τ m := by
  obtain ⟨τ,t,l⟩ := large_scale n p
  have i : c < τ := by linarith
  refine ⟨τ,enlarged g d h i,p.trans_lt i,fun _ => rfl,enlarged_complete g d s k h i,
    enlarged_kahler g d h i kg,enlarged_dominates g d h i t,fun x => boost_control g (h x) l,?_⟩
  intro x v
  exact (add_le_add (le_mul_of_one_le_left (Q_nonneg (g.property.1 x).posSemidef v)
    (show 1 ≤ τ-c by linarith)) (le_refl _)).trans (boost_lower g τ (h x) v)

theorem Equation.metric [T2Space X] (d : Equation A Ω ρ) (kg : g.Kahler)
    (h : LeviBoundary b Ω) (k : IsCompact (closure (Ω : Set X))) :
    ∃ τ m, Adjusted (openMetric g Ω) (profile ∘ inside Ω ρ) (height ∘ inside Ω ρ) τ m := by
  obtain ⟨C,p,u⟩ := d.open_bound g h k
  exact adjusted (openMetric g Ω) (open_kahler g kg Ω) (d.profile_smooth b)
    (d.height_smooth b) (d.exhausts b k) p u

end ANNS.ChapterIII.Ohsawa.Hartogs
