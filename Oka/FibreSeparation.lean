module

public import Oka.FibreRank
public import Oka.DiscreteBoundary
public import Oka.RelativeBoundary
public import Oka.ThickRelations

/-! First higher direct images of reduced ideals detect failure of interpolation on any finite set in a fibre. The source may have nilpotents. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Fibres
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Stein.Thickening AnalyticSheaf Transfer
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {U V : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)} {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
open Relative Remmert


abbrev reducedIdeal (T : Thickening R A) (E : Set X) :=
  (Layers.forget T).obj (A.vanishingIdeal E)

variable (σ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
  (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)
variable [T2Space X]

theorem interpolate_near (T : Thickening R A) (a : Atlas A)
    {E : Set X} (h : E.Finite) (hf : E ⊆ Fiber f p)
    (hz : p ∉ moduleSupport (derived σ (reducedIdeal T E) 1)) (v : E → ℂ) :
    ∃ (V : Opens Y) (hv : p ∈ V) (s : Coeff A.R (pre f V)),
      ∀ x : E, A.ev (atFibre hv ⟨x.val,hf x.property⟩) s = v x := by
  obtain ⟨t,ht⟩ := quotient_sections a (finite_isolated h) v
  have he := push_shortExact (Layers.π T) Layers.finite_id _ (ideal_exact A E)
  obtain ⟨V,k,hv,s,hs⟩ := lift_near σ he (D := ⊤) (show p ∈ (⊤ : Opens Y) from trivial) hz t
  let j : pre f V ≤ (⊤ : Opens X) := le_top
  let b : Coeff A.R (pre f V) := s
  have hq : action (quotientMap A E) (pre f V) b = rst _ j t := hs
  refine ⟨V,hv,b,fun x => ?_⟩
  let z := atFibre hv (show Fiber f p from ⟨x.val,hf x.property⟩)
  exact (value_map z (show z.val ∈ E from x.property) b).symm.trans
    ((congrArg (value z x.property) hq).trans ((value_res j z x.property t).trans (ht x)))

theorem separates_of_off (T : Thickening R A) (a : Atlas A)
    (hz : ∀ x y : Fiber f p, x ≠ y →
      p ∉ moduleSupport (derived σ (reducedIdeal T {x.val,y.val}) 1)) :
    Separates A f p := by
  intro x y hxy
  let E : Set X := {x.val,y.val}
  have hf : E ⊆ Fiber f p := by
    rintro z (hz|hz)
    · exact (show z = x.val from hz).symm ▸ x.property
    · exact (show z = y.val from hz).symm ▸ y.property
  let v (z : E) : ℂ := if z.val = x.val then 1 else 0
  obtain ⟨V,hv,s,hs⟩ := interpolate_near σ T a ((finite_singleton _).insert _) hf
    (hz x y hxy) v
  refine ⟨V,hv,s,(hs ⟨x.val,Or.inl rfl⟩).trans (ite_eq_left rfl),
    (hs ⟨y.val,Or.inr rfl⟩).trans (ite_eq_right ?_)⟩
  exact fun e => hxy (Subtype.ext e.symm)

end Oka.Grauert.Fibres
