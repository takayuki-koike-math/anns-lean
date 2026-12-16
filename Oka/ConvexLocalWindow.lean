module

public import Oka.ConvexLocalPieces

/-! An ambient polydisc attached to a finite family of functions on a local Stein quotient. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Convexity
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {A : Functions X} {B : Functions Y} {C : Functions Z}
variable {U V W : Opens X} {K L : Set X} {x : X} {I : Type} [Fintype I]

namespace Model
open Stein.Open
variable (M : Model A U)

def extend {E : Type} [Zero E] (F : M.Y → E) (x : X) : E :=
  if hx : x ∈ U then F (M.j ⟨x,hx⟩) else 0

theorem extend_val {E : Type} [Zero E] (F : M.Y → E) (x : U) :
    M.extend F x.val = F (M.j x) := dite_eq_left x.property

theorem hol_global (s : M.B.Global) : Hol A U (M.extend (M.B.val s)) :=
  M.pull_all s (M.extend_val _)

variable (P : Piece M.B)

def window : Window A where
  I := P.I
  finite := inferInstance
  f := M.extend P.f
  G := P.G
  D := P.D
  K := P.K
  compact := P.brick.compact
  convex := P.brick.convex
  small := P.small
  room := P.room'
  inner := M.back P.inner
  outer := M.back P.outer
  inc := M.back_mono P.inner_le
  image := by
    rintro _ ⟨y,hy,rfl⟩
    change M.extend P.f (y : U).val ∈ P.G
    rw [extend_val]
    exact (show M.j y ∈ P.inner from hy).2
  rep t ht := by
    obtain ⟨s,hs⟩ := M.lift ht
    obtain ⟨g,hg,e⟩ := P.scalar_rep s
    refine ⟨g,hg,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    change t (y : U).val = g (M.extend P.f (y : U).val)
    rw [extend_val]
    exact (hs y hy).trans (e ⟨M.j y,hy⟩).symm
  calculus g hg := by
    obtain ⟨s,hs⟩ := M.stein.calculus P.s P.inner g (fun x hx => hg _ hx.2)
    apply M.pullback s
    intro y hy
    rw [Function.comp_apply,extend_val]
    exact (hs ⟨M.j y,hy⟩).symm

theorem reach (hL : IsCompact L) (i : (V : Set X) ⊆ L) (k : L ⊆ U) : (M.window P).Reach V := by
  refine ⟨_,(M.compact_trace hL k).image P.continuous,?_⟩
  intro g hg
  let D : Opens M.Y :=
    ⟨{z | AnalyticAt ℂ g (P.f z)},(isOpen_analyticAt ℂ g).preimage P.continuous⟩
  obtain ⟨s,hs⟩ := M.stein.calculus P.s D g (fun _ h => h)
  have j : V ≤ M.back D := by
    intro x hx
    let y : U := ⟨x,k (i hx)⟩
    exact (M.back_iff y).mpr (hg _ ⟨M.j y,⟨y,i hx,rfl⟩,rfl⟩)
  apply Hol.mono _ j
  apply M.pullback s
  intro y hy
  change g (M.extend P.f y.val) = _
  rw [extend_val]
  exact (hs ⟨M.j y,hy⟩).symm

end Model
end Oka.Grauert.Convexity
