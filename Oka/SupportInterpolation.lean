module

public import Oka.SupportQuotientMap

/-! Interpolation by sections on the reduced support follows from vanishing of the first higher direct image of the relative ideal. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.SupportedFibres
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {V W U : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g)
variable {M N : SheafOfModules.{0} R} {L : SheafOfModules.{0} S}
open Cartan Remmert Fibres
variable {Z E : Set X} {U' W' : Opens X}



def Interpolates (A : Functions X) (f : TopCat.of X ⟶ TopCat.of Y) (p : Y) (Z : Set X) : Prop :=
  ∀ (E : Set X) (h : E ⊆ Z) (hf : E ⊆ Fiber f p), E.Finite → ∀ v : E → ℂ,
    ∃ (V : Opens Y) (hv : p ∈ V) (s : Sec (QuotientSheaf A Z) (pre f V)),
      ∀ x : E, value (atFibre hv ⟨x.val,hf x.property⟩) (h x.property) s = v x

theorem interpolate [T2Space X] (a : Atlas A) (hz : ∀ (E : Set X) (h : E ⊆ Z),
    E ⊆ Fiber f p → E.Finite →
      p ∉ moduleSupport (Relative.derived u.σ (relativeIdeal T h) 1)) :
    Interpolates A f p Z := by
  intro E h hf he v
  obtain ⟨t,ht⟩ := quotient_sections a (finite_isolated he) v
  have hi := push_shortExact (Layers.π T) Layers.finite_id _ (row_exact A h)
  obtain ⟨V,k,hv,s,hs⟩ := Relative.lift_near u.σ hi (D := ⊤)
    (show p ∈ (⊤ : Opens Y) from trivial) (hz E h hf he) t
  let j : pre f V ≤ (⊤ : Opens X) := le_top
  let b : Sec (QuotientSheaf A Z) (pre f V) := s
  have hq : action (restrict A h) _ b = rst _ j t := hs
  refine ⟨V,hv,b,fun x => ?_⟩
  let z := atFibre hv (show Fiber f p from ⟨x.val,hf x.property⟩)
  exact (restriction_value h z (show z.val ∈ E from x.property) b).symm.trans
    ((congrArg (value z x.property) hq).trans ((value_res j z x.property t).trans (ht x)))

theorem span (g : Map A B f) (ht : (push g.ringMap (QuotientSheaf A Z)).IsFiniteType) (p : Y) :
    ∃ (V : Opens Y) (_ : p ∈ V) (K : Type) (_ : Fintype K)
      (s : K → Sec (QuotientSheaf A Z) (pre f V)),
      ∀ (W : Opens Y) (i : W ≤ V) (t : Sec (QuotientSheaf A Z) (pre f W)), p ∈ W →
        ∃ (D : Opens Y) (j : D ≤ W), p ∈ D ∧ ∃ a : K → Coeff B.R D,
          (∑ k, pull g.ringMap D (a k) • rst _ (pre_le f (j.trans i)) (s k)) =
            rst _ (pre_le f j) t := by
  let F := QuotientSheaf A Z
  obtain ⟨V,hv,K,fk,s,hs⟩ := SiteSections.getSections _ ht p
  refine ⟨V,hv,K,fk,fun k => upstairs g.ringMap F V (s k),?_⟩
  intro W i t hw
  obtain ⟨D,j,r,hd,a,ha⟩ := hs W i ((upstairs g.ringMap F W).symm t) p hw
  refine ⟨D,j,hd,a,?_⟩
  have e := congrArg (upstairs g.ringMap F D) ha
  rw [map_sum] at e
  exact e
end Oka.Grauert.SupportedFibres
