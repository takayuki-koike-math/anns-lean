module

public import ANNS.ChapterIII.OhsawaHyperplaneSum

/-! # ANNS III.2.192. Eigenvalue sums for the positive collar cut in the native line metric. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2460000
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
variable {w : H n} {s : H 2}
open Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection
open QConvexity.Flatten
local notation "L₀" => ProductBundle.bundle A 1
variable {k : ℕ} {χ : X → ℝ}

theorem weighted_frame (d : A.RealCOn ∞ φ univ) (x : X) :
    ∃ r : Coframe (g.val x) (levi b φ x), r.γ = eigenvalue g (weightedMetric b d) x := by
  let a := standard b x
  let z : a.domain := atCenter L₀ b x
  rw [← weighted_curvature b d x,← center_base g L₀ x]
  let hg := (a.baseMetric g).pos z z.property
  let hr := curvature_hermitian (weightedMetric b d) a z
  refine ⟨increasingFrame hg hr,?_⟩
  have e : (increasingFrame hg hr).γ = displayEigen g (weightedMetric b d) a z :=
    increasing_values hg hr
  rw [e]
  exact funext fun i => (eigenvalue_center g (weightedMetric b d) x i).symm

def levelCut (φ : X → ℝ) := QConvexity.Flatten.cut 0 ∘ φ

theorem level_smooth (d : A.RealCOn ∞ φ univ) : A.RealCOn ∞ (levelCut φ) univ :=
  real_post d (smooth 0)

theorem level_lower (b : A.Pure n) (d : A.RealCOn ∞ φ univ) (x : X) (v : H n) :
    deriv (QConvexity.Flatten.cut 0) (φ x) * Q (levi b φ x) v ≤ Q (levi b (levelCut φ) x) v := by
  have u := center_smooth b d x
  have e := Q_comp u (((smooth 0).contDiffAt).of_le (by simp)) v
  rw [Function.comp_apply,(b.coord x).left_inv (b.mem x)] at e
  exact (le_add_of_nonneg_right (mul_nonneg (second_nonneg _ _) (sq_nonneg _))).trans e.ge

theorem level_out (b : A.Pure n) (d : A.RealCOn ∞ φ univ) (p : φ x ≤ 0) :
    levi b (levelCut φ) x = 0 := by
  have e := scalar_matrix (center_smooth b d x) (((smooth 0).contDiffAt).of_le (by simp))
  rw [Function.comp_apply,(b.coord x).left_inv (b.mem x),first_zero p,second_zero p,
    zero_smul,zero_smul,add_zero] at e
  exact e

theorem gamma_zero (d : A.RealCOn ∞ φ univ) (p : levi b φ x = 0) (h : k ≤ n) :
    gammaSum g (weightedMetric b d) h x = 0 := by
  obtain ⟨r,e⟩ := weighted_frame g d x
  rw [gammaSum,← e,firstSum]
  apply Finset.sum_eq_zero
  intro i _
  have q := r.entry (i.castLE h)
  conv_lhs at q => arg 1; rw [p]
  rw [h_matrix,Matrix.zero_mulVec,dotProduct_zero] at q
  exact_mod_cast q.symm

end ANNS.ChapterIII.Ohsawa.Hartogs
