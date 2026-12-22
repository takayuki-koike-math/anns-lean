module

public import ANNS.ChapterIII.WeierstrassOrderTransfer

/-! # Sign tests with consequences on connected open simplices -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

open scoped Classical
open Set Topology Filter ANNS.SimplicialStars
namespace ANNS.ChapterIII.Triangulations.WeierstrassLift

open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry

variable {E Y X ι I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [TopologicalSpace Y] {f : Y → E} {R S : Y → Y → Prop}

/-- The predicates forced by the analytic sign tests can depend on
connectedness, not just on the pointwise signs at two endpoints. -/
def Controls (f : Y → E) (R : Y → Y → Prop) : Prop :=
  ∃ P : E → E → Prop, (∀ x, Rule (f x) P) ∧ ∀ (κ : Type) (T : Triangulation Y κ),
    (∀ {x y}, Shared T x y → P (f x) (f y)) → ∀ {x y}, Shared T x y → R x y

theorem Controls.imp (h : Controls f R) (hs : ∀ x y, R x y → S x y) : Controls f S := by
  obtain ⟨P,hp,ht⟩ := h
  exact ⟨P,hp,fun κ T he _ _ e => hs _ _ (ht κ T he e)⟩

theorem Controls.all [Finite I] {Q : I → Y → Y → Prop}
    (h : ∀ i, Controls f (Q i)) : Controls f (fun x y => ∀ i, Q i x y) := by
  unfold Controls at h
  choose P hp ht using h
  exact ⟨fun x y => ∀ i, P i x y,fun x => Rule.all (fun i => hp i x),
    fun κ T he _ _ e i => ht i κ T (fun e => he e i) e⟩

theorem Controls.analytic {a : E → ℝ} (ha : ∀ y, AnalyticAt ℝ a (f y)) :
    Controls f (fun x y => a (f x) = 0 ↔ a (f y) = 0) :=
  ⟨fun x y => MatchSign (a x) (a y),fun x => Rule.sign (ha x),
    fun _ _ he _ _ e => (he e).zero⟩

theorem Controls.sign {g : Y → ℝ} (h : Controls f (fun x y => g x = 0 ↔ g y = 0))
    (hg : Continuous g) : Controls f (fun x y => MatchSign (g x) (g y)) := by
  obtain ⟨P,hp,ht⟩ := h
  refine ⟨P,hp,?_⟩
  intro κ T he
  exact sign_on_faces hg ⟨isClosed_eq hg continuous_const,fun e => (ht κ T he e).mp⟩

theorem Controls.refine {T : Triangulation X ι} {V : Triangulation X (Finset ι)}
    {e : Y → X} {s : Finset ι} [CompactSpace Y]
    (hs : ∀ x, e x ∈ core T s) (h : Controls (coords T s ∘ e) R)
    (he : IsEmbedding e) (ht : OnFaces T (range e)) (hv : Nested.Subdivides T V) :
    ∃ κ : Type, ∃ W : Triangulation Y κ, ∀ {x y}, Shared W x y → Shared V (e x) (e y) ∧ R x y := by
  obtain ⟨P,hp,hr⟩ := h
  have tr : OrderTransfer T e (fun x y => P (coords T s (e x)) (coords T s (e y))) := by
    refine ⟨s,hs,fun u => (hp u).imp ?_⟩
    intro p q he' x y hx hy _
    rwa [hx,hy]
  obtain ⟨κ,W,hw⟩ := tr.refine he ht hv
  exact ⟨κ,W,fun e => ⟨(hw e).1,hr κ W (fun e' => (hw e').2) e⟩⟩

end ANNS.ChapterIII.Triangulations.WeierstrassLift
