module

public import Oka.RingedArrowScalars

/-! Canonical map from a direct-image stalk to a source stalk over it. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Ringed
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk StalkModule
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y} {U V W : Opens Y}
variable (σ : Arrow R S f)
variable (c : ℂ →+* Coeff S ⊤) (d : ℂ →+* Coeff R ⊤) (x : X)
variable {M M' : SheafOfModules.{0} S} {N N' : SheafOfModules.{0} R}
variable (v : M ⟶ push σ N)

def evaluate (h : f x ∈ U) : Sec (push σ N) U →+ G d N x where
  toFun s := germ d N (show x ∈ pre f U from h) (upstairs σ N U s)
  map_zero' := by rw [map_zero,at_zero]
  map_add' s t := by rw [map_add,at_add]

theorem evaluate_res (i : V ≤ U) (h : f x ∈ V) (s : Sec (push σ N) U) :
    evaluate σ d x h (rst _ i s) = evaluate σ d x (i h) s :=
  at_res d (pre_le f i) (show x ∈ pre f V from h) (upstairs σ N U s)

theorem defined (z : G c (push σ N) (f x)) :
    ∃ t : G d N x, ∀ (U : Opens Y) (h : f x ∈ U) (s : Sec (push σ N) U),
      germ c _ h s = z → t = evaluate σ d x h s := by
  obtain ⟨U,_,hu,s,rfl⟩ := repr z (show f x ∈ (⊤ : Opens Y) from trivial)
  refine ⟨evaluate σ d x hu s,fun V hv t e => ?_⟩
  obtain ⟨W,hw,i,j,he⟩ := common e
  rw [← evaluate_res σ d x j hw,← evaluate_res σ d x i hw t,he]

def toGerm : G c (push σ N) (f x) →+ G d N x where
  toFun z := (defined σ c d x z).choose
  map_zero' := by
    have e := (defined σ c d x (0 : G c (push σ N) (f x))).choose_spec ⊤ trivial 0 (at_zero c _)
    exact e.trans (map_zero _)
  map_add' := by
    intro y z
    obtain ⟨U,_,hu,s,rfl⟩ := repr y (show f x ∈ (⊤ : Opens Y) from trivial)
    obtain ⟨V,i,hv,t,rfl⟩ := repr z hu
    rw [← at_res c i hv s,← at_add]
    rw [(defined σ c d x _).choose_spec V hv (rst _ i s + t) rfl,
      (defined σ c d x _).choose_spec V hv (rst _ i s) rfl,
      (defined σ c d x _).choose_spec V hv t rfl,map_add]

theorem toGerm_germ (h : f x ∈ U) (s : Sec (push σ N) U) :
    toGerm σ c d x (germ c _ h s) =
      germ d N (show x ∈ pre f U from h) (upstairs σ N U s) :=
  (defined σ c d x _).choose_spec U h s rfl
end Oka.Grauert.Ringed
