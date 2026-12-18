module

public import Oka.NormalizeOpen
public import Oka.AnalyticStalkValue

/-! Holomorphic representatives of actual stalks on an abstract reduced space. Equality is agreement on a neighbourhood. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticGerm
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing Normalize
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {A : Functions X} {B : Functions Y} {C : Functions Z}
variable {x : X} {y : Y} {U V W : Opens X}
variable {f g : X → ℂ} {r s : stalk A.R x}
variable {j : TopCat.of X ⟶ TopCat.of Y} {I J : Type}

/-- The given total function represents the specified germ. -/
def Rep (A : Functions X) {x : X} (r : stalk A.R x) (f : X → ℂ) : Prop :=
  ∃ (U : Opens X) (h : x ∈ U) (a : Coeff A.R U),
    germ A.R h a = r ∧ ∀ y : U, A.ev y a = f y

theorem from_section (h : x ∈ U) (a : Coeff A.R U) :
    Rep A (germ A.R h a) (sectionFn A U a) :=
  ⟨U,h,a,rfl,fun y => (sectionFn_apply a y.property).symm⟩

theorem represents (r : stalk A.R x) : ∃ f : X → ℂ, Rep A r f := by
  obtain ⟨U,_,hu,a,rfl⟩ := StalkRing.repr r (show x ∈ (⊤ : Opens X) from trivial)
  exact ⟨_,from_section hu a⟩

theorem of_hol (h : Hol A x f) : ∃ r : stalk A.R x, Rep A r f := by
  obtain ⟨U,hu,a,k⟩ := h
  exact ⟨germ A.R hu a,U,hu,a,rfl,k⟩

theorem Rep.hol (h : Rep A r f) : Hol A x f := by
  obtain ⟨U,hu,a,_,k⟩ := h
  exact ⟨U,hu,a,k⟩

theorem Rep.congr (h : Rep A r f) (k : f =ᶠ[𝓝 x] g) : Rep A r g := by
  obtain ⟨U,hu,a,rfl,e⟩ := h
  obtain ⟨L,t,o,hl⟩ := mem_nhds_iff.mp k
  let V := U ⊓ (⟨L,o⟩ : Opens X)
  have i : V ≤ U := inf_le_left
  refine ⟨V,⟨hu,hl⟩,ρ A.R i a,StalkRing.restrict _ i _ _,fun z => ?_⟩
  rw [A.res,e]
  exact t z.property.2

theorem Rep.unique (h : Rep A r f) (k : Rep A s f) : r = s := by
  obtain ⟨U,hu,a,rfl,e⟩ := h
  obtain ⟨V,hv,b,rfl,d⟩ := k
  have hw : x ∈ U ⊓ V := ⟨hu,hv⟩
  rw [← StalkRing.restrict A.R inf_le_left hw a,← StalkRing.restrict A.R inf_le_right hw b]
  apply congrArg
  exact A.ext fun z => by rw [A.res,A.res,e,d]

theorem Rep.eq (h : Rep A r f) (k : Rep A r g) : f =ᶠ[𝓝 x] g := by
  obtain ⟨U,hu,a,rfl,e⟩ := h
  obtain ⟨V,hv,b,t,d⟩ := k
  obtain ⟨W,hw,i,j,w⟩ := StalkRing.common t
  filter_upwards [W.isOpen.mem_nhds hw] with z hz
  have l := congrArg (A.ev (⟨z,hz⟩ : W)) w
  rw [A.res,A.res,e,d] at l
  exact l.symm

theorem Rep.eval (h : Rep A r f) : StalkRing.eval A.trivialThickening x r = f x := by
  obtain ⟨U,hu,a,rfl,e⟩ := h
  rw [eval_germ]
  exact e ⟨x,hu⟩
end Oka.Grauert.AnalyticGerm
