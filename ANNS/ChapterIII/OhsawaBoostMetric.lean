module

public import ANNS.ChapterIII.OhsawaBoost
public import ANNS.ChapterIII.GlobalLeviMatrix
public import ANNS.ChapterIII.ClosedHessianForm

/-! # ANNS III.2.192. Construction of the metric by a Levi potential and proof of its Kähler property. -/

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

theorem boost_formula (d : A.RealCOn ∞ φ univ) (τ : ℝ)
    (ha : A.Admits ⟨n,a⟩) (m : z ∈ a.target) :
    b.matrixIn (boost g φ τ) a =ᶠ[𝓝 z]
      τ • b.matrixIn g.val a + Strict.matrix (φ ∘ a.symm) := by
  filter_upwards [Fundamental.Metric.globalLevi_near (h:=b) d ha m] with y hy
  rw [Pi.add_apply,← hy]
  change b.matrixIn (τ • g.val + Fundamental.Metric.globalLevi b φ) a y = _
  simp only [matrixIn,pull,Pi.add_apply,Pi.smul_apply,Matrix.transpose_add,
    Matrix.transpose_smul,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul]

def enlarged (d : A.RealCOn ∞ φ univ) (h : ∀ x, BarrierAt g φ ψ c x)
    (p : c < τ) : Fundamental.Metric b := by
  refine ⟨boost g φ τ,fun x => boost_pos g d (h x) p,?_⟩
  intro a ha z m i j
  have s : ContDiffAt ℝ ∞ (φ ∘ a.symm) z := by
    have e : ContDiffAt ℝ ∞ (φ ∘ a.symm) (a (a.symm z)) :=
      (Atlas.realC_iff ha (a.map_target m)).mp (d _ trivial)
    rwa [a.right_inv m] at e
  apply (((g.property.2 a ha z m i j).const_smul τ).add
    (hessian_smooth s i j)).congr_of_eventuallyEq
  filter_upwards [boost_formula g d τ ha m] with y hy
  exact congrArg (fun T : OneOne.Mat n => T i j) hy

theorem form_scaled (P : H n → OneOne.Mat n) (τ : ℝ) :
    NormalCoordinates.form (τ • P) = τ • NormalCoordinates.form P := by
  funext z
  simp only [NormalCoordinates.form,Pi.smul_apply,Matrix.smul_apply,
    mul_smul_comm,smul_assoc,Finset.smul_sum]

theorem enlarged_kahler (d : A.RealCOn ∞ φ univ) (h : ∀ x, BarrierAt g φ ψ c x)
    (p : c < τ) (k : g.Kahler) : (enlarged g d h p).Kahler := by
  intro x
  apply ((enlarged g d h p).at_point_iff x).mpr
  let a := b.coord x
  have w := a.map_source (b.mem x)
  have e : NormalCoordinates.form (b.matrixIn (enlarged g d h p).val a) =ᶠ[𝓝 (a x)]
      NormalCoordinates.form (τ • b.matrixIn g.val a + Strict.matrix (φ ∘ a.symm)) := by
    filter_upwards [boost_formula g d τ (b.admitted x) w] with z hz
    simp only [NormalCoordinates.form,enlarged,a,hz]
  rw [e.extDeriv_eq]
  have l : ContDiffAt ℝ ∞ (φ ∘ a.symm) (a x) :=
    (Atlas.realC_iff (b.admitted x) (b.mem x)).mp (d x trivial)
  apply add_hessian_closed l
  · exact fun i j => (g.property.2 a (b.admitted x) _ w i j).const_smul τ
  rw [form_scaled,extDeriv_smul,(g.at_point_iff x).mp (k x),smul_zero]

end ANNS.ChapterIII.Ohsawa.Hartogs
