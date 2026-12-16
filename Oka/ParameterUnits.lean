module

public import Oka.ParameterAction
public import Oka.CoefficientCuts

/-! Local inversion lifts through an arbitrary locally nilpotent thickening, using only the stated product condition. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Parameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Horseshoe
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {V W U : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {M N : SheafOfModules.{0} R} {L : SheafOfModules.{0} S}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}


theorem correct (D : Thickening S B) {n : ℕ} {r : Coeff S U}
    (h : Kills D.π n r) {s t : Coeff S U} (e : D.map U (t * s) = 1) :
    ∃ w : Coeff S U, w * s = r := by
  induction n generalizing r with
  | zero =>
    change r = 0 at h
    exact ⟨0,by rw [zero_mul,h]⟩
  | succ n ih =>
    have he : D.map U (1 - t * s) = 0 := by rw [map_sub,map_one,e,sub_self]
    have hs := h U le_rfl _ he
    rw [Transfer.ρ_id] at hs
    obtain ⟨w,hw⟩ := ih hs
    exact ⟨w + r*t,by rw [add_mul,hw,mul_sub,mul_one,mul_assoc,sub_add_cancel]⟩

def value (D : Thickening S B) (z : Coeff S ⊤) (p : Y) : ℂ := B.val (D.map ⊤ z) p

theorem inverse (b : Atlas B) (D : Thickening S B) (p : Y) (z : Coeff S ⊤)
    (h : value D z p ≠ 0) :
    ∃ W : Opens Y, p ∈ W ∧ ∃ d, d * ρ S (le_top (a := W)) z = 1 := by
  obtain ⟨V,hv,t,ht⟩ := b.inverse p (D.map ⊤ z) h
  obtain ⟨U,i,hu,w,hw⟩ := D.onto t p hv
  obtain ⟨L,hl,n,hn⟩ := D.nil p
  let k : U ⊓ L ≤ U := inf_le_left
  have he : D.map U (w * ρ S le_top z) = 1 := by
    change D.map U w = _ at hw
    rw [map_mul,hw,← Transfer.rr i (le_top (a := V)) z,D.map_res,D.map_res,
      ← map_mul,ht,map_one]
  have hx := D.kills_res hn (inf_le_right (a := U))
  rw [map_one] at hx
  refine ⟨U ⊓ L,⟨hu,hl⟩,correct D hx (t := ρ S k w) ?_⟩
  rw [← Transfer.rr k (le_top (a := U)) z,← map_mul,D.map_res,he,map_one]

theorem value_pull (u : Layers.Lift T D g) (z : Coeff S ⊤) (x : X) :
    value T (pull u.σ ⊤ z) x = value D z (f x) := by
  change A.ev ⟨x,show x ∈ pre f ⊤ from trivial⟩ (T.map (pre f ⊤) (pull u.σ ⊤ z)) = _
  rw [u.square]
  exact g.ev _ _

end Oka.Grauert.Parameter
