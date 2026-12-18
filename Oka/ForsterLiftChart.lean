module

public import Oka.ForsterChartDomain
public import Oka.ForsterSolved

/-! A fixed smaller patch with bounded lifts for all global sections, obtained by solving on the ambient chart. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Forster
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein AnalyticSpace ComplexStalk LocalRank SteinFactor
variable {X : AnalyticSpace} {M : SheafOfModules.{0} X.R} {n d : ℕ} {x : X}
variable {I : Type} [Fintype I] {V D : Opens (Coordinates.space I)}
variable {U Q : Opens X} {L : Opens V}

namespace Direct
variable (j : OpenPart.space U ⟶ OpenPart.space V)

theorem lift_chart (s : Fin n → Sec M ⊤) (p : U) (h : j.base p ∈ L)
    (e : ∀ t : Sec (sheaf j M) L, ∃ a, lin (send j ∘ s) (le_top (a := L)) a = t) :
    ∃ F : Forster.Frame M n, p.val ∈ F.U ∧ Fintype.card F.I = Fintype.card I ∧ F.Lifts := by
  obtain ⟨D,l,hD,b⟩ := shrink (I := I) (Open.up V L) ((Open.up_mem V (j.base p)).mpr h)
  obtain ⟨Q,i,k,v,w⟩ := source j l p hD
  let P : Patch Q D := ⟨OpenPart.restrict i ≫ j ≫ OpenPart.inclusion V,v⟩
  let F : Forster.Frame M n := ⟨Q,I,inferInstance,D,P,s⟩
  refine ⟨F,k,rfl,?_⟩
  intro t
  obtain ⟨a,ha⟩ := e (rst (sheaf j M) le_top (send j t))
  choose u hu using fun r => b (a r)
  refine ⟨u,?_⟩
  intro y hy
  let q : Q := ⟨y,hy⟩
  let z : U := ⟨y,i hy⟩
  have m : F.matrix hy u = fun r =>
      back j z (StalkRing.germ (OpenPart.space V).R (w q) (a r)) := by
    funext r
    refine (P.at_eq q (u r)).trans ?_
    rw [hu]
    exact align j l i q (v q) (w q) (a r)
  rw [F.formula,m]
  exact solved j s t a ha z (w q)

end Direct
end Oka.Grauert.Forster
