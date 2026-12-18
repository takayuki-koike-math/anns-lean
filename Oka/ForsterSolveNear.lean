module

public import Oka.ForsterDirectGeneration

/-! On a reduced analytic ambient space, a finite generating list at one stalk solves all equations on the same neighbourhood. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Forster
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein
variable {X : Type} [TopologicalSpace X] {A : Functions X}
variable {U V W : Opens X} {I J : Type} [Fintype I] [Fintype J]
variable {p : X}
open scoped Cut.Charts

variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable {M : SheafOfModules.{0} A.R}

theorem solve_near (a : Atlas A) (c : ℂ →+* Coeff A.R ⊤)
    (m : Coherent A.R M) (s : I → Sec M ⊤) (p : X)
    (g : LocalRank.generates c M p (LocalRank.germs c s trivial)) :
    ∃ (W : Opens X), p ∈ W ∧ ∀ t : Sec M W, ∃ v, lin s (le_top (a := W)) v = t := by
  obtain ⟨U,r,h,e⟩ := LocalRank.near_generates c (s := s) m.1
    (show p ∈ (⊤ : Opens X) from trivial) g
  have he : GeneratesOn M U s := by
    intro V i t x hx
    obtain ⟨T,k,hx',v,hv⟩ := e.expand i t x hx
    simp only [rst_rst] at hv
    exact ⟨T,k,hx',v,hv⟩
  obtain ⟨W,l,t,_,_,H⟩ := a.small_stein p U h
  exact ⟨W,t,Presentation.solve_open H m he l⟩
end Oka.Grauert.Forster
