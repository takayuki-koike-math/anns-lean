module

public import Oka.LocalAnalyticSets
public import Oka.GlobalConstants
public import Oka.AtlasIdeal

/-! A closed discrete subset is analytic by local Stein coordinates. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf
variable {X : Type} [TopologicalSpace X] {A : Functions X}
variable {E : Set X} {p : X} {U V W : Opens X}


theorem Atlas.equations_point (a : Atlas A) (p : X) : EquationsAt A {p} p := by
  obtain ⟨U,_,hu,H⟩ := a p ⊤ trivial
  let t : U := ⟨p,hu⟩
  let B := onOpen A U
  obtain ⟨I,F,s,W,hw,hc⟩ := IsStein.coordinates H t
  let D := Open.up U W
  let k : D ≤ Open.up U ⊤ := Open.up_mono U le_top
  let f (i : I) : Coeff A.R D := ρ A.R k (s i) -
    ρ A.R le_top (a.scalars (B.tuple s t i))
  refine ⟨D,(Open.up_mem U t).mpr hw,I,F,f,?_⟩
  rintro ⟨_,x,hx,rfl⟩
  have h (i : I) : A.ev (U := D) ⟨x.val,⟨x,hx,rfl⟩⟩ (f i) =
      B.tuple s x i - B.tuple s t i := by
    rw [show f i = _ - _ from rfl,map_sub,A.res,A.res,a.ev_scalars]
    rfl
  change x.val = p ↔ ∀ i, A.ev (U := D) ⟨x.val,⟨x,hx,rfl⟩⟩ (f i) = 0
  simp only [h,sub_eq_zero]
  constructor
  · intro he
    have e : x = t := Subtype.ext he
    rw [e]
    exact fun _ => rfl
  · exact fun he => congrArg Subtype.val (hc.inj hx hw (funext he))

theorem Atlas.analytic_discrete (a : Atlas A) (h : IsClosed E)
    (hd : ∀ p ∈ E, ∀ᶠ x in 𝓝 p, x ∈ E → x = p) : AnalyticSubset A E := by
  rw [analytic_iff_equations]
  intro p
  by_cases hp : p ∈ E
  · apply (a.equations_point p).congr
    filter_upwards [hd p hp] with x hx
    exact ⟨fun he => (show x = p from he).symm ▸ hp,hx⟩
  apply (EquationsAt.empty A p).congr
  filter_upwards [h.isOpen_compl.mem_nhds hp] with x hx
  exact ⟨False.elim,fun he => hx he⟩

theorem finite_isolated [T1Space X] (h : E.Finite) (p : X) :
    ∀ᶠ x in 𝓝 p, x ∈ E → x = p := by
  filter_upwards [(h.sdiff (t := {p})).isClosed.isOpen_compl.mem_nhds
    (show p ∈ (E \ {p})ᶜ by simp)] with x hx he
  exact by_contradiction fun hn => hx ⟨he,hn⟩

theorem Atlas.analytic_finite [T1Space X] (a : Atlas A) (h : E.Finite) :
    AnalyticSubset A E := a.analytic_discrete h.isClosed (fun p _ => finite_isolated h p)

end Oka.Grauert
