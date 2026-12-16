module

public import Oka.ConvexStability

/-! Approximate a tuple from a Stein model by global functions with simultaneous control on the ambient polydisc. -/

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

variable [LocallyCompactSpace X] (H : Convex A) [T2Space X] [SecondCountableTopology X] (a : Atlas A)

def descendGlobal (s : A.Global) : (functions H a).Global :=
  ρ A.R (le_top (a := pre (π A) ⊤)) s

theorem value_global (s : A.Global) (z : Space A) :
    (functions H a).val (descendGlobal H a s) z = A.val s (select z) :=
  A.res le_top ⟨select z,trivial⟩ s

theorem value_point (s : A.Global) (x : X) :
    (functions H a).val (descendGlobal H a s) (point A x) = A.val s x :=
  (value_global H a s _).trans (((same A _ _).mp (point_select (point A x))) s)

namespace Model
variable (M : Model A U) (P : Piece M.B)
variable (hK : IsCompact K) (hu : A.hull K ⊆ U) (i : (M.back P.outer : Set X) ⊆ K)

include hK hu i

theorem approximate_tuple {ε : ℝ} (he : 0 < ε) :
    ∃ (t : P.I → (functions H a).Global) (g : P.V → P.V),
      AnalyticOnNhd ℂ g P.G ∧ (∀ z ∈ P.G, ‖g z‖ ≤ ε) ∧
        ∀ y : U, M.j y ∈ P.inner →
          (functions H a).tuple t (point A y.val) = P.f (M.j y) + g (P.f (M.j y)) := by
  choose s hs using fun j => approximate_in a H (M.window P) hK hu i (M.hol_global (P.s j)) he
  choose f hf hb ef using hs
  let g : P.V → P.V := fun z j => f j z
  refine ⟨descendGlobal H a ∘ s,g,fun z hz => AnalyticAt.pi (fun j => hf j z hz),?_,?_⟩
  · intro z hz
    exact (pi_norm_le_iff_of_nonneg he.le).mpr (fun j => hb j z hz)
  · intro y hy
    funext j
    have e : A.val (s j) y.val - M.extend (M.B.val (P.s j)) y.val =
        f j (M.extend P.f y.val) := ef j y.val ((M.back_iff y).mpr hy)
    rw [extend_val,extend_val,sub_eq_iff_eq_add,add_comm] at e
    exact (value_point H a _ _).trans e

end Model
end Oka.Grauert.Convexity
