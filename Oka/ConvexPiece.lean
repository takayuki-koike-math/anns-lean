module

public import Oka.ConvexChain

/-! A Stein polyhedron inside any prescribed neighborhood of the holomorphic hull. -/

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

theorem piece_inside [LocallyCompactSpace X] (H : IsStein A) (hk : IsCompact K)
    (hu : A.hull K ⊆ U) :
    ∃ P : Piece A, P.outer ≤ U ∧ K ⊆ P.inner := by
  obtain ⟨B,hb,hi,hBU⟩ := exists_compact_between (H.convex K hk) U.isOpen hu
  obtain ⟨I,fi,s,hs⟩ := H.ready hb
  obtain ⟨J,fj,t,r,R,hr,hK,hb'⟩ := barrier hb hi
  have hau (i : I) : ∃ a : ℝ, ∀ x ∈ K, ‖A.val (s i) x‖ < a := by
    obtain ⟨b,hb⟩ := hk.bddAbove_image (A.continuous (s i)).norm.continuousOn
    exact ⟨b+1,fun x hx => (hb ⟨x,hx,rfl⟩).trans_lt (lt_add_one _)⟩
  choose a ha using hau
  let u : I ⊕ J → A.Global := Sum.elim s t
  let P : Piece A := {
    I := I ⊕ J
    finite := inferInstance
    s := u
    r := Sum.elim a r
    R := Sum.elim (fun i => a i+1) R
    room := by rintro (i|j); exact lt_add_one _; exact hr j
    B := B
    compact := hb
    ready := hs.more Sum.inl (fun _ => rfl)
    away := fun x hx h => hb' x hx (fun j => h (.inr j)) }
  refine ⟨P,P.to_B.trans hBU,fun x hx => ⟨hi (A.sub_hull K hx),?_⟩⟩
  change P.f x ∈ P.G
  intro i
  rw [Metric.mem_ball,Pi.zero_apply,dist_zero_right]
  cases i with
  | inl i => exact ha i x hx
  | inr j => exact hK _ hx j
end Oka.Grauert.Convexity
