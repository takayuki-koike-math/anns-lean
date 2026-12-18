module

public import Oka.AnalyticDimensionHeight
public import Oka.IdealFamilySum

/-! The germ ideal of the intersection with a level set, and its dimension lower bound. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticDimension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing Normalize AnalyticGerm AnalyticSets
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y} {x p : X} {y : Y}
variable {E F K : Set X} {U : Opens X}

open scoped ENat

theorem vanishing_along (A : Functions X) (E : Set X) (p : X) :
    vanishing A E p = Components.along A.trivialThickening E p := by
  ext r
  obtain ⟨U,_,h,s,rfl⟩ := StalkRing.repr r (show p ∈ (⊤ : Opens X) from trivial)
  rw [vanishes_iff (from_section h s),Components.along_iff A.trivialThickening h]
  apply eventually_congr
  filter_upwards [U.isOpen.eventually_mem h] with x hx
  rw [sectionFn_apply _ hx]
  exact ⟨fun t _ => t,fun t => t hx⟩

theorem level_ideal (a : Atlas A) (h : AnalyticSubset A E) (s : A.Global) (c : ℂ) (p : X) :
    vanishing A (E ∩ {x | A.val s x = c}) p =
      (vanishing A E p ⊔ Ideal.span {global A.R p (s - a.scalars c)}).radical := by
  let D := A.trivialThickening
  let v := s - a.scalars c
  let P := Components.along D E
  let Q : IdealFamily.Ideals A.R := fun x => Ideal.span {global A.R x v}
  have l : IdealFamily.Local (P ⊔ Q) :=
    (IdealFamily.analytic D a h).sup (IdealFamily.global_single v)
  have e : IdealFamily.zeros (P ⊔ Q) = E ∩ {x | A.val s x = c} := by
    rw [IdealFamily.zeros_sup D a,IdealFamily.zeros_along D h.closed,IdealFamily.zeros_single D a]
    apply congrArg (fun Z => E ∩ Z)
    ext z
    change A.ev (U := ⊤) ⟨z,trivial⟩ (s - a.scalars c) = 0 ↔ A.val s z = c
    rw [map_sub,a.ev_scalars,sub_eq_zero]
    rfl
  rw [vanishing_along,vanishing_along,← e,← l.radical_eq D a]
  rfl

theorem level_lower (a : Atlas A) (h : AnalyticSubset A E) (s : A.Global) (hp : p ∈ E) :
    localDim A E p ≤ localDim A (E ∩ {x | A.val s x = A.val s p}) p + 1 := by
  let _ : IsNoetherianRing (baseStalk A p) := StalkRing.noetherian A.trivialThickening a p
  let _ : IsLocalRing (baseStalk A p) := StalkRing.isLocal A.trivialThickening a p
  have t := vanishing_ne_top A
    (show p ∈ E ∩ {x | A.val s x = A.val s p} from ⟨hp,rfl⟩)
  unfold localDim germRing
  rw [level_ideal a h,quotient_radical]
  rw [level_ideal a h] at t
  exact quotient_lower _ _ (fun e => t (top_unique (e.ge.trans Ideal.le_radical)))
end Oka.Grauert.AnalyticDimension
