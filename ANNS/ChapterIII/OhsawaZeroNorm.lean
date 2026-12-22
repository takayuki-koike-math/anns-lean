module

public import ANNS.ChapterIII.OhsawaZeroTest
public import ANNS.ChapterIII.NadelLocalFields

/-! # ANNS III.2.192. Zero continuation preserves the pointwise norms of tests and their differentials. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2550000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Ohsawa.Hartogs

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5500
open ComplexTangent ComplexGeometry Filter Set Function
open scoped Topology ContDiff Manifold ComplexOrder ComplexConjugate
open HolBundle HolBundle.Presentation Bidegree Bidegree.WithFrame
open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped TensorProduct Bundle InnerProductSpace LinearPMap
open Hodge MeasureTheory HodgeVolume GraphCore L2Existence
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {x y : X} {n p q r : ℕ}
variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (_root_.Bundle.TotalSpace (H 1) V)] {P : Presentation A V 1}
variable {b : A.Pure n} (g : Fundamental.Metric b) {h k : P.Metric}
variable {M c : ℝ}
variable {χ : X → ℝ}
local notation "L₀" => ProductBundle.bundle A 1
open Atlas Atlas.Pure

open Dolbeault
local notation "ℒ" => ScalarForms.line A
local notation "𝕙" => Ohsawa.flatLine b
open scoped Matrix
variable {K : Set X} {i j l : ℕ}
open ScalarForms (line)
open ScalarForms.Smooth (Sections coeff coeff_bar coeff_ext bar standard_metric)

open Serre
variable {Ω : Opens X}
local notation "𝒪ₚ" b:arg Ω:arg => Atlas.open_pure b Ω
local notation "∂₀" Ω:arg => frontier (Ω : Set X)
local notation "ℒΩ" => ScalarForms.line (A.openAtlas Ω)
local notation "g₀" => openMetric g Ω
local notation "h₀" => Ohsawa.flatLine (𝒪ₚ b Ω)

open Wirtinger
variable {f F : X → ℂ} {v : Tests (line A) 0 0} 

variable {t s : Tests (line (A.openAtlas Ω)) 0 0} {u w : Tests (line A) 0 0}


theorem ZeroExt.value (a : ZeroExt t v) : ExtendedNorm g t v := by
  obtain ⟨f,h,r,K,_,k,hK⟩ := a
  constructor
  · intro x
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [recorded_norm g r,recorded_norm g₀ h]
    rfl
  exact fun _ hx => Nadel.atFibre_off g 𝕙 hK (fun m => hx (k m))

theorem first_restrict (b : A.Pure n) (Ω : Opens X) (x : Ω) (f : X → ℂ) :
    firstColumn ((Ω : Set X).domRestrict f ∘ ((𝒪ₚ b Ω).coord x).symm)
      ((𝒪ₚ b Ω).coord x x) = firstColumn (f ∘ (b.coord x.val).symm) (b.coord x.val x.val) := by
  rw [OnOpen.value b Ω]
  unfold firstColumn
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Levi.Db_congr (Nemirovski.restrict_near b Ω x f)]

variable [T2Space X]

theorem ZeroExt.derivative (a : ZeroExt t v) :
    ExtendedNorm g (testD ℒΩ 0 0 t) (testD ℒ 0 0 v) := by
  obtain ⟨f,h,r,K,c,k,hK⟩ := a
  constructor
  · intro x
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [recorded_derivative g r,recorded_derivative g₀ h,first_restrict b Ω]
    rfl
  exact fun _ hx => Nadel.atFibre_off g 𝕙 (hK.anti c.isClosed) (fun m => hx (k m))

end ANNS.ChapterIII.Ohsawa.Hartogs


