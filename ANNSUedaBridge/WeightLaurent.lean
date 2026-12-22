module

public import ANNSUedaBridge.TaylorModes
public import ANNSUedaBridge.LineBundleDilation
public import ANNSUedaBridge.MonomialCocycle
public import Mathlib.Analysis.Calculus.Deriv.CompMul

/-! # ANNS IV.3.4. Fiber derivatives coincide with the Laurent coefficient -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
open ANNS.ChapterIII ANNS.ChapterIII.FiberExpansion ANNS.ChapterIII.FiberExpansion.Line
namespace LinearTube

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open Descent Descent.Frame OrderedCech OrderedCech.Comparison
open Set Function
open scoped Topology
attribute [local instance] OrderedCech.has_ext
open ComplexGeometry ComplexGeometry.AnalyticGeometry
open Potentials.FlatLines
open ANNS.ChapterIII.UedaEstimate.Cech
open Filter ComplexTangent HolBundle
open UedaEstimate UedaEstimate.Cech UedaEstimate.Bundle Laurent
open scoped Bundle
variable {X : TopCat.{0}} {B : ComplexGeometry.Atlas X} {V : X → Type}
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (_root_.Bundle.TotalSpace (H 1) V)]
variable (P : HolBundle.Presentation B V 1)
variable {A D : Opens ℂ} {x : X} {w : ℂ}
variable (u : P.I → Torus) {z : Total V} {a : Edges P.U Torus}
variable {i j : P.I}
open scoped ANNS.ChapterIII.SectionTopology

variable (h : P.IsUnitaryFlat) (r : Radial A)
variable {F G : P.I → P.I → X → ℂ → ℂ} {s : P.I → X → ℂ → ℂ}
variable (p : Represents P a)
variable {m : ℕ} (l : PlaneCover P)
open ANNS.NonnegativeCohomology ANNS.ChapterIII.Bumping
open scoped ANNS.ChapterIII.SectionTopology.Cech
attribute [local instance] Scalar.models
open Kazama
attribute [local instance] oneScalars

namespace Monomial
open Overlap

theorem iterated (g : ℂ → ℂ) (z : ℂ) (n : ℕ) :
    iteratedDeriv n (fun t => g (z*t)) 0 = z^n * iteratedDeriv n g 0 := by
  induction n generalizing g with
  | zero => simp
  | succ n ih =>
    have e : deriv (fun t => g (z*t)) = fun t => z * deriv g (z*t) :=
      funext (deriv_comp_mul_left z g)
    rw [iteratedDeriv_succ',iteratedDeriv_succ' (f:=g),e,iteratedDeriv_const_mul_field,
      ih (deriv g),pow_succ']
    ring

theorem radial_piece (r : Radial A) (e : 0 ∈ A) (n : ℕ) {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g A) (z : ℂ) {v : ℂ → ℂ}
    (h : v =ᶠ[𝓝 0] fun t => g (t*z)) :
    Homogeneous.coeff n v = expand A g n * z^n := by
  have h' : v =ᶠ[𝓝 0] fun t => g (z*t) := by
    filter_upwards [h] with t ht using ht.trans (congrArg g (mul_comm t z))
  rw [r.regular hg e]
  change (n.factorial:ℂ)⁻¹ * iteratedDeriv n v 0 =
    ((n.factorial:ℂ)⁻¹ * iteratedDeriv n g 0) * z^n
  rw [h'.iteratedDeriv_eq,iterated]
  ring

theorem coord_scale (i : P.I) (y : Total V) (t : ℂ) :
    coord P u i (LinearModel.scale t y) = t * coord P u i y := by
  change _ * (P.read i y.proj (t • y.snd)) 0 = t * (_ * (P.read i y.proj y.snd) 0)
  rw [map_smul,Pi.smul_apply,smul_eq_mul]
  ring

end Monomial
end LinearTube
end
end ANNS.ChapterIV.JetTopology
