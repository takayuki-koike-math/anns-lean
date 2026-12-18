module

public import Oka.NormalizeFiniteStalk

/-! Uniqueness of the integral closure identification, independently of the model. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [NormedAddCommGroup W] [NormedSpace ℂ W]
variable {Z : Set V} {T : Set W} {u : X → V} {v : V → X}
variable {I : Type} [Fintype I]
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of X)} {E : Set X}
variable {R : Type} [Ring R] {l : Filter V}

local notation "C" => Closure (baseStalk A p)
local notation "K" => FractionRing (baseStalk A p)
local notation "ι" => algebraMap (baseStalk A p) (FractionRing (baseStalk A p))

theorem fraction_value (e : imageStalk A p →ₐ[baseStalk A p] C)
    {d b : baseStalk A p} {z : imageStalk A p}
    (h : z * scalarAt A p d = scalarAt A p b) :
    (e z).val * ι d = ι b := by
  have t := congrArg e h
  rw [map_mul,← scalarAt_eq,← scalarAt_eq,e.commutes,e.commutes] at t
  exact congrArg Subtype.val t

/-- No automorphism of the normalization algebra over the base is hidden
in the choice of coordinates. Even algebra maps to the integral closure are unique. -/
theorem unique_hom (a : Atlas A) (e f : imageStalk A p →ₐ[baseStalk A p] C) : e = f := by
  obtain ⟨d,hd,h⟩ := stalk_denominator a p
  ext z
  obtain ⟨b,hb⟩ := h z
  exact (IsLocalization.map_units K (⟨d,hd⟩ : nonZeroDivisors (baseStalk A p))).mul_left_inj.mp
    ((fraction_value e hb).trans (fraction_value f hb).symm)

theorem integral_unique (a : Atlas A) (e : imageStalk A p ≃ₐ[baseStalk A p] C) :
    e = integralEquiv a p := by
  apply AlgEquiv.ext
  intro z
  exact DFunLike.congr_fun (unique_hom a e.toAlgHom (integralEquiv a p).toAlgHom) z

theorem Model.canonical [FiniteDimensional ℂ V] (m : Model A Z u v p) (a : Atlas A) :
    m.normalizationEquiv a = integralEquiv a p :=
  integral_unique a _
end Oka.Grauert.Normalize
