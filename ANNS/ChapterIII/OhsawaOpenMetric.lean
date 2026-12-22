module

public import ANNS.ChapterIII.OhsawaGlobalBarrier

/-! # ANNS III.2.192. Restriction of the ambient Hermitian and Kähler metrics to an open submanifold. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2680000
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

theorem central_smooth {M : X → OneOne.Mat n}
    (s : ∀ x, NormalCoordinates.Smooth (b.matrixIn M (b.coord x)) (b.coord x x))
    (a : OpenPartialHomeomorph X (H n)) (ha : A.Admits ⟨n,a⟩) (z : H n) (m : z ∈ a.target) :
    NormalCoordinates.Smooth (b.matrixIn M a) z := by
  let x := a.symm z
  have u : z ∈ (between a (b.coord x)).source := ⟨m,b.mem x⟩
  have p := NormalCoordinates.smooth_pull
    (a:=b.matrixIn M (b.coord x)) (s x) ((transition ha (b.admitted x)).forward z u)
  intro i j
  apply (p i j).congr_of_eventuallyEq
  filter_upwards [b.matrix_near M ha (b.admitted x) u] with y hy
  exact congrArg (fun T : OneOne.Mat n => T i j) hy

theorem open_matrix_at (M : X → OneOne.Mat n) (x y : Ω)
    (e : y ∈ ((𝒪ₚ b Ω).coord x).source) :
    (𝒪ₚ b Ω).matrixIn (M ∘ Subtype.val) ((𝒪ₚ b Ω).coord x) ((𝒪ₚ b Ω).coord x y) =
      b.matrixIn M (b.coord x.val) (b.coord x.val y.val) := by
  simp only [matrixIn,Atlas.Pure.toPoint,((𝒪ₚ b Ω).coord x).left_inv e,
    (b.coord x.val).left_inv (OnOpen.image b Ω e),Function.comp_apply]
  exact congrArg (pull (M y.val)) (OnOpen.jacobian b Ω x y y e)

theorem open_matrix (M : X → OneOne.Mat n) (x : Ω) :
    (𝒪ₚ b Ω).matrixIn (M ∘ Subtype.val) ((𝒪ₚ b Ω).coord x) =ᶠ[𝓝 (b.coord x.val x.val)]
      b.matrixIn M (b.coord x.val) := by
  let a := (𝒪ₚ b Ω).coord x
  have m : b.coord x.val x.val ∈ a.target := by
    rw [← OnOpen.value b Ω x x]
    exact a.map_source ((𝒪ₚ b Ω).mem x)
  filter_upwards [a.open_target.mem_nhds m] with z hz
  have h := open_matrix_at (b:=b) M x (a.symm z) (a.map_target hz)
  rw [← OnOpen.value b Ω x (a.symm z),a.right_inv hz] at h
  exact h

def openMetric (Ω : Opens X) : Fundamental.Metric (𝒪ₚ b Ω) := by
  refine ⟨g.val ∘ Subtype.val,fun x => g.property.1 x.val,central_smooth ?_⟩
  intro x
  rw [OnOpen.value b Ω]
  intro i j
  apply (g.property.2 _ (b.admitted _) _ ((b.coord x.val).map_source (b.mem x.val)) i j).congr_of_eventuallyEq
  filter_upwards [open_matrix (b:=b) g.val x] with z hz
  exact congrArg (fun T : OneOne.Mat n => T i j) hz

theorem open_kahler (h : g.Kahler) (Ω : Opens X) : (openMetric g Ω).Kahler := by
  intro x
  apply ((openMetric g Ω).at_point_iff x).mpr
  rw [OnOpen.value b Ω]
  have e : NormalCoordinates.form ((𝒪ₚ b Ω).matrixIn (openMetric g Ω).val ((𝒪ₚ b Ω).coord x))
      =ᶠ[𝓝 (b.coord x.val x.val)] NormalCoordinates.form (b.matrixIn g.val (b.coord x.val)) := by
    filter_upwards [open_matrix (b:=b) g.val x] with z hz
    simp only [NormalCoordinates.form,openMetric,hz]
  rw [e.extDeriv_eq]
  exact (g.at_point_iff x.val).mp (h _)

end ANNS.ChapterIII.Ohsawa.Hartogs
