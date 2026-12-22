module

public import ANNS.ChapterIII.OhsawaTwoGrowth

/-! # ANNS III.2.192. Small perturbation supported in the positive boundary patch. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2120000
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

theorem compact_levi_lower (d : A.RealCOn ∞ φ univ) (k : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ v, -C * Q (g.val x) v ≤ Q (levi b φ x) v := by
  obtain ⟨C,p,u⟩ := uniform_near (P:=BarrierAt g φ (fun _ => 0)) k
    (fun a c _ l _ h => BarrierAt.mono g l h) (by
      intro x _
      obtain ⟨c,p,l⟩ := interior_bound g (Ω:=⊤) d (const_smooth A 0) (x:=x) trivial
      exact ⟨c,p,l.mono fun _ j => j trivial⟩)
  refine ⟨C,p,fun x m v => ?_⟩
  have j := (u x m).self_of_nhds v
  exact (le_add_of_nonneg_right (by positivity)).trans j

theorem levi_scalar (b : A.Pure n) (d : A.RealCOn ∞ φ univ) (a : ℝ) (x : X) :
    levi b (a • φ) x = a • levi b φ x := Strict.matrix_smul (center_smooth b d x) a

theorem small_cut [T2Space X] {U : Opens X} (i : x ∈ U) (k : IsCompact K) :
    ∃ χ : X → ℝ, A.RealCOn ∞ χ univ ∧ 0 < χ x ∧ (∀ y ∉ U, χ y = 0) ∧
      ∀ y ∈ K, ∀ v, -allowance n * Q (g.val y) v ≤ Q (levi b χ y) v := by
  obtain ⟨r,d,t,j⟩ := point_cutoff (A:=A) i
  obtain ⟨C,c,u⟩ := compact_levi_lower g d k
  let a := allowance n / (C+1)
  have q : 0 < a := div_pos (allowance_pos n) (by linarith)
  have p : a*C ≤ allowance n := by
    have l : a*(C+1) = allowance n := div_mul_cancel₀ _ (by linarith)
    linarith
  refine ⟨a • r,real_smul d a,by simpa [j] using q,
    fun y h => by simp [(t y h).self_of_nhds],fun y h v => ?_⟩
  rw [levi_scalar b d,Q_scale]
  linarith only [mul_le_mul_of_nonneg_left (u y h v) q.le,
    mul_le_mul_of_nonneg_right p (Q_nonneg (g.property.1 y).posSemidef v)]

theorem Equation.positive_inside (d : Equation A Ω ρ) (m : x ∈ ∂₀ Ω)
    (s : Continuous φ) (p : 0 < φ x) :
    ∃ y : Ω, 0 < (profile ∘ inside Ω ρ + inside Ω φ) y := by
  obtain ⟨t,q,r⟩ := exists_between p
  have l : ∀ᶠ a in 𝓝 (ρ x), a < 0 → -t < profile a := by
    rw [d.zero m]
    exact eventually_nhdsWithin_iff.mp (profile_limit.eventually (lt_mem_nhds (neg_neg_of_pos q)))
  have h := ((real_cont d.smooth).continuousAt.eventually l).and
    (s.continuousAt.eventually (lt_mem_nhds r))
  obtain ⟨y,⟨a,b⟩,e⟩ := mem_closure_iff_nhds.mp m.1 _ h
  refine ⟨⟨y,e⟩,?_⟩
  change 0 < profile (ρ y) + φ y
  linarith only [a (d.thin y e).1,b]

end ANNS.ChapterIII.Ohsawa.Hartogs
