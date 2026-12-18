module

public import Oka.SplitExtensionGenerators

/-! The split extension of a thickening by a module of finite type is again a thickening of the same reduction. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.SplitExtension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf SiteSections
variable {X : Type} [TopologicalSpace X]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)} {A : Functions X}
variable (T : Thickening R A) (M : SheafOfModules.{0} R)
variable {U V P Q : Opens X} {x : X} {I : Type}

def thickening (m : M.IsFiniteType) : Thickening (sheaf T M) A where
  π := reduction T M
  comm := by
    intro U s t
    exact mul_comm (show Pair T M U from s) (show Pair T M U from t)
  onto := by
    intro U a x hx
    obtain ⟨V,i,hv,b,t⟩ := T.onto a x hx
    exact ⟨V,i,hv,incl T M V b,t⟩
  finite := by
    intro x
    obtain ⟨U,hx,I,fi,a,d,h⟩ := T.finite x
    obtain ⟨V,hy,J,fj,b,k⟩ := getSections M m x
    refine ⟨U ⊓ V,⟨hx,hy⟩,I ⊕ J,inferInstance,family T M a b,family_zero T M a b d,?_⟩
    intro W l s e y wh
    let z : Pair T M W := s
    obtain ⟨Q,i,hq,c,hc⟩ := h (l.trans inf_le_left) z.fst e y wh
    obtain ⟨P,j,r,hp,v,hv⟩ := k Q (i.trans (l.trans inf_le_right)) (rst M i z.snd) y hq
    let t := j.trans i
    let w (a : I) := ρ R j (c a)
    refine ⟨P,t,hp,fun n => incl T M P (Sum.elim w v n),?_⟩
    apply family_sum T M a b (t.trans l) w v (cut T M t z)
    · exact (restrict_sum a _ c hc j).trans (rr j i z.fst)
    · exact hv.trans (rst_rst M j i z.snd)
  nil := nilpotent T M

variable (m : M.IsFiniteType)

theorem reduce (s : Pair T M U) : (thickening T M m).map U s = T.map U s.fst := rfl

def scalars (d : ℂ →+* Coeff R ⊤) : ℂ →+* Coeff (sheaf T M) ⊤ :=
  (incl T M ⊤).comp d
end Oka.Grauert.SplitExtension
