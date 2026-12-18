module

public import Oka.ProjectiveFamilyMaps

/-! The parameter is regular on the structure sheaf and on all of its submodules. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ProjectiveFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein ProjectiveLine
open scoped Oka.Grauert.ProjectiveLine
open Curve
local instance : LocallyCompactSpace LineSupport.Line := isClosed_univ.locallyCompactSpace


def horizontal (x : Sphere) : TopCat.of Base ⟶ TopCat.of Total :=
  TopCat.ofHom ⟨pair x,(continuous_const.prodMk continuous_subtypeVal).subtype_mk _⟩

theorem avoid {V : Opens Total} {x : Total} (hx : x ∈ V) (p : Base) :
    ∃ y ∈ V, π y ≠ p := by
  by_cases e : π x = p
  · have h : π x ∈ pre (horizontal (fst x)) V := hx
    obtain ⟨t,ht,hn⟩ := plane.other h
    exact ⟨pair (fst x) t,ht,fun he => hn (he.trans e.symm)⟩
  exact ⟨x,hx,e⟩

theorem cancel (p : Base) {U : Opens Total} (s : Coeff A.R U)
    (h : ρ A.R le_top (z p) * s = 0) : s = 0 := by
  apply A.ext
  intro x
  rw [map_zero]
  by_contra hn
  obtain ⟨V,i,hv,hV⟩ := near_nonzero x.property hn
  obtain ⟨y,hy,he⟩ := avoid hv p
  have e := congrArg (A.ev ⟨y,i hy⟩) h
  rw [map_mul,z_value,map_zero] at e
  exact hV ⟨y,hy⟩ ((mul_eq_zero.mp e).resolve_left
    (sub_ne_zero.mpr (fun h => he (Subtype.ext h))))

theorem regular (p : Base) :
    Parameter.Regular family structureModule (plane.parameter p) := by
  apply (SheafOfModules.forget A.R).mono_of_mono_map
  apply PresheafOfModules.mono_of_injective
  intro U
  change Function.Injective (fun x : Coeff A.R U.unop => ρ A.R le_top (z p) * x)
  intro x y he
  dsimp only at he
  exact sub_eq_zero.mp (cancel p _ (by rw [mul_sub,he,sub_self]))

theorem regular_submodule {M : SheafOfModules.{0} A.R} (i : M ⟶ structureModule)
    [Mono i] (p : Base) : Parameter.Regular family M (plane.parameter p) := by
  have h : Mono (Parameter.times (unthick A) structureModule (z p)) := regular p
  have : Mono (Parameter.times (unthick A) M (z p) ≫ i) := by
    rw [Parameter.natural]
    exact mono_comp _ _
  exact mono_of_mono (Parameter.times (unthick A) M (z p)) i

end Oka.Grauert.ProjectiveFamily
