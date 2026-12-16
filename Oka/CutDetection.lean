module

public import Oka.CutLocalKernel

/-! Germ membership detects a section relation on a neighbourhood. Only finitely many coefficients must be shrunk simultaneously. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Cut
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf Montel
variable {X : Type} [TopologicalSpace X] {A : Functions X} {M : SheafOfModules.{0} A.R}
variable {U W L : Opens X} {I : Type} [Fintype I]
namespace Place
variable (D : Place A W) (p : W) (i : W ≤ U) (s : I → Sec M U)



def Represents (a : I → Entire.E D.V) (b : Row A.R I W) :=
  ∀ r (z : W), Entire.val (a r) (D.j z) = A.ev z (b r)

theorem belongs {a : I → Entire.E D.V} {b : Row A.R I W}
    (h : D.Represents a b) (e : lin s i b = 0) :
    (fun r => Entire.germ (D.j p) (a r)) ∈ D.kernel p i s :=
  ⟨fun r => Entire.val (a r),fun _ => Entire.analytic _ _,fun _ => rfl,
    W,le_rfl,p.property,b,e,fun r z => (h r z).symm⟩

theorem detect {a : I → Entire.E D.V} {b : Row A.R I W}
    (h : D.Represents a b) (e : (fun r => Entire.germ (D.j p) (a r)) ∈ D.kernel p i s) :
    ∃ (L : Opens X) (l : L ≤ W), p.val ∈ L ∧ lin s (l.trans i) (cut l b) = 0 := by
  obtain ⟨f,hf,ef,T,t,ht,y,hy,ey⟩ := e
  have hn : ∀ᶠ z in 𝓝 p, ∀ r, f r (D.j z) = Entire.val (a r) (D.j z) :=
    eventually_all.mpr fun r => (D.cont.tendsto p).eventually
      ((germAt_eq_iff (hf r) (Entire.analytic _ _)).mp (ef r))
  obtain ⟨L,l,hl,he⟩ := small_open p hn
  let c : L ⊓ T ≤ L := inf_le_left
  let d : L ⊓ T ≤ T := inf_le_right
  have eq : cut (c.trans l) b = cut d y := by
    funext r
    apply A.ext
    intro z
    simp only [cut,A.res,ey,← h r]
    exact (he (Opens.inclusion c z) r).symm
  refine ⟨L ⊓ T,c.trans l,⟨hl,ht⟩,?_⟩
  rw [eq,← lin_cut s (t.trans i) y d,hy,rst_zero]

end Place

end Oka.Grauert.Cut
