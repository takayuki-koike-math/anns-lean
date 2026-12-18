module

public import Oka.ComplexStalkExact
public import Oka.FibreInterpolation

/-! The map from a direct-image stalk to the family of germs over its fibre. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FibreStalk
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf ComplexStalk
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {f : TopCat.of X ⟶ TopCat.of Y} {p : Y}
variable (σ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
  (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)
variable (c : ℂ →+* Coeff S ⊤) (d : ℂ →+* Coeff R ⊤)
variable (M : SheafOfModules.{0} R) {N : SheafOfModules.{0} R}
variable (hd : (pull σ ⊤).comp c = d)


def values (h : p ∈ U) (s : Sec (push σ M) U) (x : Fiber f p) :=
  germ d M (Fibres.atFibre h x).property (upstairs σ M U s)

theorem values_res (i : V ≤ U) (hv : p ∈ V) (s : Sec (push σ M) U) :
    values σ d M hv (rst _ i s) = values σ d M (i hv) s :=
  funext fun x => at_res d (pre_le f i) (Fibres.atFibre hv x).property (upstairs σ M U s)

theorem defined (w : G c (push σ M) p) :
    ∃ t : ∀ x : Fiber f p, G d M x.val, ∀ (U : Opens Y) (h : p ∈ U)
      (s : Sec (push σ M) U), germ c _ h s = w → t = values σ d M h s := by
  obtain ⟨U,_,hu,s,rfl⟩ := repr w (show p ∈ (⊤ : Opens Y) from trivial)
  refine ⟨values σ d M hu s,fun V hv t e => ?_⟩
  obtain ⟨W,hw,i,j,he⟩ := common e
  rw [← values_res σ d M j hw,← values_res σ d M i hw t,he]

def value (w : G c (push σ M) p) := (defined σ c d M w).choose

theorem value_germ (h : p ∈ U) (s : Sec (push σ M) U) :
    value σ c d M (germ c _ h s) = values σ d M h s :=
  (defined σ c d M _).choose_spec U h s rfl

def toFibre (hd : (pull σ ⊤).comp c = d) (p : Y) :
    G c (push σ M) p →ₗ[ℂ] (∀ x : Fiber f p, G d M x.val) where
  toFun := value σ c d M
  map_add' := by
    intro x y
    obtain ⟨U,_,hu,s,rfl⟩ := repr x (show p ∈ (⊤ : Opens Y) from trivial)
    obtain ⟨V,i,hv,t,rfl⟩ := repr y hu
    rw [← at_res c i hv s,← at_add,value_germ,value_germ,value_germ]
    exact funext fun z => at_add d (Fibres.atFibre hv z).property _ _
  map_smul' := by
    intro a x
    obtain ⟨U,_,hu,s,rfl⟩ := repr x (show p ∈ (⊤ : Opens Y) from trivial)
    rw [← at_scale,value_germ,value_germ]
    funext z
    have e := at_scale d (Fibres.atFibre hu z).property a (upstairs σ M U s)
    have hi : ρ R (le_top (a := pre f U)) (d a) =
        pull σ U (ρ S le_top (c a)) := by
      rw [← hd]
      exact pull_res σ (le_top (a := U)) (c a)
    rw [hi] at e
    exact e
end Oka.Grauert.FibreStalk
