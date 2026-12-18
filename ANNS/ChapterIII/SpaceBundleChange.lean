module

public import ANNS.ChapterIII.LiftAtlas

/-! # ANNS III.2.58. Local holomorphic changes of frames, with no compatibility assumed -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

namespace SpaceBundle

open RankDescent Descent Descent.Frame Bundle Matrix
open scoped CousinData.Vector Bundle

variable {X : LocRingSpC} {D E : Opens X.space} {r : ℕ}

namespace Object
variable {P Q : Object X r} {ι : Type}

/-- Candidate local matrices of a bundle isomorphism on a common refinement. -/
structure Local (P Q : Object X r) (ι : Type) where
  W : ι → Opens X.space
  cover : iSup W = ⊤
  l : ι → P.A.I
  k : ι → Q.A.I
  left : ∀ i, W i ≤ P.A.U (l i)
  right : ∀ i, W i ≤ Q.A.U (k i)
  ψ : ∀ i, Mat X r (W i)

def Local.change (h : IsComplexSpace X) (u : Local P Q ι) :
    CousinData.Change P.charts.cocycle Q.charts.cocycle ι where
  W i := (u.W i).carrier
  opened i := (u.W i).isOpen
  cover x := Opens.mem_iSup.mp (show x ∈ iSup u.W by rw [u.cover]; trivial)
  l := u.l
  r := u.k
  left i _ hx := (P.memU _).mpr (u.left i hx)
  right i _ hx := (Q.memU _).mpr (u.right i hx)
  ψ i := realize X (u.ψ i)
  cont i := continuous_realize h _

theorem Local.compatible (h : IsComplexSpace X) (hr : Reduced X) (u : Local P Q ι) :
    (u.change h).Compatible ↔
      ∀ i j (T : Opens X.space) (a : T ≤ u.W i) (b : T ≤ u.W j),
        resGL a (u.ψ i) * P.A.g (u.l i) (u.l j) (a.trans (u.left i)) (b.trans (u.left j)) =
        Q.A.g (u.k i) (u.k j) (a.trans (u.right i)) (b.trans (u.right j)) * resGL b (u.ψ j) := by
  rw [(u.change h).compatible_iff]
  constructor
  · intro c i j T a b
    apply eval_ext h hr
    intro x
    rw [map_mul,map_mul,eval_res,eval_res,eval_g,eval_g]
    have e := c i j x.val (a x.property) (b x.property)
    change realize X (u.ψ i) x.val * P.charts.cocycle.transition (u.l i) (u.l j) x.val =
      Q.charts.cocycle.transition (u.k i) (u.k j) x.val * realize X (u.ψ j) x.val at e
    rw [P.coord _ _ _ (u.left i (a x.property)) (u.left j (b x.property)),
      Q.coord _ _ _ (u.right i (a x.property)) (u.right j (b x.property)),
      realize_at (u.ψ i) _ (a x.property),realize_at (u.ψ j) _ (b x.property)] at e
    exact e
  · intro c i j x hi hj
    let T := u.W i ⊓ u.W j
    let y : T := ⟨x,hi,hj⟩
    have e := congrArg (eval X y) (c i j T inf_le_left inf_le_right)
    rw [map_mul,map_mul,eval_res,eval_res,eval_g,eval_g] at e
    change realize X (u.ψ i) x * P.charts.cocycle.transition (u.l i) (u.l j) x =
      Q.charts.cocycle.transition (u.k i) (u.k j) x * realize X (u.ψ j) x
    rw [P.coord _ _ _ (u.left i hi) (u.left j hj),
      Q.coord _ _ _ (u.right i hi) (u.right j hj),
      realize_at (u.ψ i) x hi,realize_at (u.ψ j) x hj]
    exact e

end Object

end SpaceBundle

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
