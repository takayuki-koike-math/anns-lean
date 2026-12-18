module

public import Oka.JetInterpolationDiscrete
public import Oka.FormalComparisonReduction

/-! Prescribe jets of solutions of a fixed sheaf equation. The kernel sheaf supplies the correction, so the right hand side stays unchanged. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.JetInterpolation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk StalkRing StalkModule Stein.Thickening LocalRank
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {M N : SheafOfModules.{0} S} {K L E : Set Y} {p y : Y} {U V W : Opens Y}
variable {I J : Type} [Fintype I] [Fintype J]
variable (d : Remmert.Isolated E) (b : Atlas B) (hM : Coherent S M) (hN : Coherent S N)
variable (w : M ⟶ N)
variable [T2Space Y] [LocallyCompactSpace Y] [SigmaCompactSpace Y] (H : IsStein B)

omit [T2Space Y] [LocallyCompactSpace Y] [SigmaCompactSpace Y] in
theorem at_map (s : Sec M ⊤) (y : Y) :
    morph c y w (atPoint c M y s) = atPoint c N y (action w ⊤ s) :=
  morph_germ c w trivial s

include D d b hM hN H

theorem homogeneous (n : E → ℕ) (v : ∀ y : E, G c M y.val)
    (h : ∀ y, morph c y.val w (v y) = 0) :
    ∃ s : Sec M ⊤, action w ⊤ s = 0 ∧ ∀ y : E,
      atPoint c M y.val s - v y ∈ power D c M y.val (n y) := by
  choose t ht using fun y : E =>
    (ComplexStalk.exact c y.val (ShortComplex.exact_kernel w) (v y)).mp (h y)
  obtain ⟨x,hx⟩ := jets D c b (kernel_coherent w hM hN) H d n t
  refine ⟨action (kernel.ι w) ⊤ x,by rw [action_comp,kernel.condition]; rfl,fun y => ?_⟩
  have e := FormalLifts.preserve c y.val (maximal D y.val) (kernel.ι w) (n := n y)
    (v := atPoint c (kernel w) y.val x - t y) (hx y)
  rw [map_sub,at_map] at e
  have k : morph c y.val (kernel.ι w) (t y) = v y := ht y
  rw [k] at e
  exact e

theorem equation (s : Sec N ⊤) (hs : ∃ t, action w ⊤ t = s)
    (n : E → ℕ) (v : ∀ y : E, G c M y.val)
    (h : ∀ y : E, morph c y.val w (v y) = atPoint c N y.val s) :
    ∃ t, action w ⊤ t = s ∧ ∀ y : E,
      atPoint c M y.val t - v y ∈ power D c M y.val (n y) := by
  obtain ⟨t,rfl⟩ := hs
  obtain ⟨x,hx,he⟩ := homogeneous D c d b hM hN w H n
    (fun y => v y - atPoint c M y.val t) (fun y => by rw [map_sub,h,at_map,sub_self])
  refine ⟨x+t,by rw [map_add,hx,zero_add],fun y => ?_⟩
  have e : atPoint c M y.val (x+t) = atPoint c M y.val x + atPoint c M y.val t :=
    at_add c _ _ _
  rw [e,show atPoint c M y.val x + atPoint c M y.val t - v y =
    atPoint c M y.val x - (v y - atPoint c M y.val t) by abel]
  exact he y
end Oka.Grauert.JetInterpolation
