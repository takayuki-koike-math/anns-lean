module

public import Oka.SteinEmbedding
public import Oka.SteinA

/-! Entire extension and Cartan A and B via a single finite-dimensional embedding.
Here all stages are inverse images of concentric polydiscs for the same embedding. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Stein
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 470000
open AnalyticSheaf Transfer Cartan
variable {X : Type} [TopologicalSpace X]
variable {U W T : Opens X} {I J L : Type} {p : X}
variable {A : Functions X}
variable {d : ℕ} {K B : Set X}
variable [Fintype I] {s : I → A.Global}


theorem analytic_range (he : Topology.IsClosedEmbedding (A.tuple s))
    (hc : A.Coordinates s ⊤) (z : I → ℂ) :
    Second.AnalyticSetAt (range (A.tuple s)) z := by
  by_cases hz : z ∈ range (A.tuple s)
  · obtain ⟨p,rfl⟩ := hz
    simpa only [Opens.coe_top,image_univ] using hc.image ⊤ le_rfl p trivial
  · refine ⟨1,fun _ _ => 1,fun _ => analyticAt_const,?_⟩
    filter_upwards [he.isClosed_range.isOpen_compl.mem_nhds hz] with w hw
    exact ⟨fun h => (hw h).elim,fun e => (one_ne_zero (e 0)).elim⟩

theorem entire_lift (he : Topology.IsClosedEmbedding (A.tuple s))
    (hc : A.Coordinates s ⊤) (a : A.Global) :
    ∃ g : (I → ℂ) → ℂ, AnalyticOnNhd ℂ g univ ∧ ∀ x : X, g (A.tuple s x) = A.val a x := by
  let f := fun z => if h : z ∈ range (A.tuple s) then A.val a h.choose else 0
  have hf (x) : f (A.tuple s x) = A.val a x := by
    have h : A.tuple s x ∈ range (A.tuple s) := ⟨x,rfl⟩
    rw [show f (A.tuple s x) = A.val a h.choose from dite_eq_left h,
      he.injective h.choose_spec]
  have hl : LocalRestriction (range (A.tuple s)) f := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨g,hg,he⟩ := hc.repr x trivial ⊤ trivial a
    refine ⟨g,hg,?_⟩
    filter_upwards [hc.inverse x trivial _ he] with z hz h
    obtain ⟨y,rfl⟩ := h
    exact (hz y trivial rfl trivial).symm.trans (hf y).symm
  obtain ⟨g,hg,hg'⟩ := entire_extension_of_germs (analytic_range he hc) hl
  exact ⟨g,hg,fun x => (hg' ⟨x,rfl⟩).trans (hf x)⟩

open Metric

def ballPiece (hs : IsProperMap (A.tuple s)) (hc : A.Coordinates s ⊤) (n : ℕ) : Piece A where
  I := I
  finite := inferInstance
  s := s
  r _ := n+1
  R _ := n+2
  room _ := by linarith
  B := A.tuple s ⁻¹' closedBall 0 (n+2)
  compact := hs.isCompact_preimage (isCompact_closedBall _ _)
  ready := ⟨hc.inj.mono (subset_univ _),fun _ _ => ⟨⊤,trivial,hc⟩⟩
  away x _ hx := by
    have he : A.tuple s x ∈ ball 0 (n+2) := by
      rw [mem_ball,dist_pi_lt_iff (by positivity)]
      exact fun i => by simpa only [Pi.zero_apply,dist_zero_right] using! hx i
    apply mem_interior_iff_mem_nhds.mpr
    exact mem_of_superset ((isOpen_ball.preimage (A.tuple_cont s)).mem_nhds he)
      (preimage_mono ball_subset_closedBall)

theorem ballPiece_inner (hs : IsProperMap (A.tuple s)) (hc : A.Coordinates s ⊤)
    {n : ℕ} {x : X} (h : ‖A.tuple s x‖ < n+1) : x ∈ (ballPiece hs hc n).inner := by
  have hz (i : I) : ‖A.val (s i) x‖ < (n:ℝ)+1 :=
    (norm_le_pi_norm (A.tuple s x) i).trans_lt h
  have hd : A.tuple s x ∈ closedBall 0 (n+2) := by
    rw [mem_closedBall,dist_zero_right]; linarith
  refine ⟨(ballPiece hs hc n).away x hd (fun i => ?_),?_⟩
  · change ‖A.val (s i) x‖ < (n:ℝ)+2
    linarith [hz i]
  · intro i
    rw [mem_ball,Pi.zero_apply,dist_zero_right]
    exact hz i

def embeddedTower (hs : IsProperMap (A.tuple s)) (hc : A.Coordinates s ⊤) : Tower A where
  P n := ballPiece hs hc (2*n)
  link n x hx := by
    change A.tuple s x ∈ closedBall 0 (↑(2*n : ℕ)+2) at hx
    rw [mem_closedBall,dist_zero_right] at hx
    apply ballPiece_inner
    push_cast at *
    linarith
  cover x := by
    obtain ⟨n,hn⟩ := exists_nat_gt ‖A.tuple s x‖
    refine ⟨n,ballPiece_inner _ _ ?_⟩
    push_cast
    linarith [norm_nonneg (A.tuple s x)]

variable [T2Space X] [LocallyCompactSpace X] [SigmaCompactSpace X]

theorem IsStein.embedding_entire (H : IsStein A) (D : LocalDimensionLE A d) :
    ∃ t : Fin (6*d+3) → A.Global, Topology.IsClosedEmbedding (A.tuple t) ∧
      A.Coordinates t ⊤ ∧ (∀ z, Second.AnalyticSetAt (range (A.tuple t)) z) ∧
      ∀ a : A.Global, ∃ g : (Fin (6*d+3) → ℂ) → ℂ,
        AnalyticOnNhd ℂ g univ ∧ ∀ x, g (A.tuple t x) = A.val a x := by
  obtain ⟨t,_,he,hc⟩ := H.embedding D
  exact ⟨t,he,hc,analytic_range he hc,entire_lift he hc⟩

theorem IsStein.cartan_via_embedding (H : IsStein A) (D : LocalDimensionLE A d)
    {M : SheafOfModules.{0} A.R} (hm : Coherent A.R M) :
    Epi (M.freeHomEquiv.symm (id : M.sections → M.sections)) ∧
      ∀ q : ℕ, 0 < q → Subsingleton (((SheafOfModules.toSheaf _).obj M).H q) := by
  obtain ⟨s,hs,_,hc⟩ := H.embedding D
  let E := embeddedTower hs hc
  refine ⟨E.theoremA H hm,?_⟩
  rintro (_|n) hq
  · exact (lt_irrefl _ hq).elim
  · exact E.theoremB H hm n

end Oka.Stein
