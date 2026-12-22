module

public import ANNS.ChapterIII.OhsawaSublevels

/-! # ANNS III.2.192. Positivity, tangential lower bound and radial control for the enlarged metric. -/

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

theorem positive_Q (e : M.IsHermitian) (s : ∀ v ≠ 0, 0 < Q M v) : M.PosDef := by
  rw [← Matrix.transpose_transpose M]
  apply Matrix.PosDef.transpose
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  refine ⟨e.transpose,fun v n => ?_⟩
  change 0 < OneOne.h M v v
  have w := congrArg Complex.im (h_symm e v v)
  rw [Complex.conj_im] at w
  exact Complex.pos_iff.mpr ⟨s v n,by linarith⟩

def boost (g : Fundamental.Metric b) (φ : X → ℝ) (τ : ℝ) (x : X) :=
  τ • g.val x + levi b φ x

theorem boost_hermitian (d : A.RealCOn ∞ φ univ) (τ : ℝ) (x : X) :
    (boost g φ τ x).IsHermitian :=
  ((g.property.1 x).isHermitian.smul (show IsSelfAdjoint τ from rfl)).add
    (Plurisubharmonic.hermitian (center_smooth b d x))

theorem boost_lower (τ : ℝ) (h : BarrierAt g φ ψ c x) (v : H n) :
    (τ-c)*Q (g.val x) v + 4*‖del (ψ ∘ (b.coord x).symm) (b.coord x x) v‖^2 ≤
      Q (boost g φ τ x) v := by
  rw [boost,Q_add,Q_scale]
  linarith only [h v]

theorem boost_pos (d : A.RealCOn ∞ φ univ) (h : BarrierAt g φ ψ c x)
    (t : c < τ) : (boost g φ τ x).PosDef := by
  apply positive_Q (boost_hermitian g d τ x)
  intro v w
  refine lt_of_lt_of_le ?_ (boost_lower g τ h v)
  exact add_pos_of_pos_of_nonneg
    (mul_pos (sub_pos.mpr t) (Q_pos (g.property.1 x) w)) (by positivity)

theorem boost_dominates (d : A.RealCOn ∞ φ univ) (h : BarrierAt g φ ψ c x)
    (t : c+1 < τ) : (boost g φ τ x - g.val x).PosSemidef := by
  refine (positive_Q ((boost_hermitian g d τ x).sub (g.property.1 x).isHermitian) ?_).posSemidef
  intro v w
  rw [Q_sub]
  have e : Q (g.val x) v < (τ-c)*Q (g.val x) v :=
    lt_mul_of_one_lt_left (Q_pos (g.property.1 x) w) (by linarith)
  exact sub_pos.mpr (e.trans_le
    ((le_add_of_nonneg_right (by positivity)).trans (boost_lower g τ h v)))

end ANNS.ChapterIII.Ohsawa.Hartogs
