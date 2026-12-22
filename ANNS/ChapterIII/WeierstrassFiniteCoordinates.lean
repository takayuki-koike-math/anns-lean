module

public import ANNS.ChapterIII.WeierstrassRecovered

/-! # A finite weighted coordinate model around an arbitrary compact subset -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

open scoped Classical
open Set Topology Filter ANNS.SimplicialStars
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open Triangulations Underlying ComplexTangent CWBridge WeierstrassLift

variable {X J : Type} [TopologicalSpace X] {C : X → Chart X} {n : ℕ}
    {U : J → Set X} {L : Set X}

theorem finite_coordinates [Finite J] (ha : RealAtlas C n)
    (hU : ∀ j, CoordinateBall C (U j)) (ho : ∀ j, IsOpen (U j))
    (hl : ∀ x ∈ L, ∃ j, x ∈ U j) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
      (_ : FiniteDimensional ℝ E) (f : X → E), Continuous f ∧ ∀ x ∈ L, Recovered C f x := by
  let _ := Fintype.ofFinite J
  choose p b a hd using fun j => (hU j).component ha (ho j)
  let V (j) := ℝ × H (C (p j)).dim
  let E := ∀ j : J, V j
  let f (x : X) : E := fun j => a j x
  have hc : Continuous f := continuous_pi (fun j => (hd j).2.2.1)
  refine ⟨E,inferInstance,inferInstance,inferInstance,f,hc,?_⟩
  intro x hx
  obtain ⟨j,hj⟩ := hl x hx
  let e := (C (p j)).e
  let w (y : E) := (y j).1
  let u (y : E) := (y j).2
  let h (y : E) := (w y)⁻¹ • u y
  let q := e.symm ∘ h
  have h₁ : AnalyticAt ℝ w (f x) := ((ContinuousLinearMap.fst ℝ ℝ (H (C (p j)).dim)).analyticAt _).comp
    ((ContinuousLinearMap.proj j : E →L[ℝ] V j).analyticAt _)
  have h₂ : AnalyticAt ℝ u (f x) := ((ContinuousLinearMap.snd ℝ ℝ (H (C (p j)).dim)).analyticAt _).comp
    ((ContinuousLinearMap.proj j : E →L[ℝ] V j).analyticAt _)
  have nz (z : X) (hz : z ∈ U j) : w (f z) ≠ 0 := by
    change (a j z).1 ≠ 0
    rw [(hd j).2.2.2.1 z hz]
    exact (hd j).2.1 _ hz
  have inv (z : X) (hz : z ∈ U j) : h (f z) = e z := by
    change (a j z).1⁻¹ • (a j z).2 = e z
    rw [(hd j).2.2.2.1 _ hz]
    exact inv_smul_smul₀ ((hd j).2.1 _ hz) _
  have hs (z : X) (hz : z ∈ U j) : z ∈ e.source := (hd j).1 (subset_closure hz)
  have recover (z : X) (hz : z ∈ U j) : q (f z) = z := by
    exact (congrArg e.symm (inv _ hz)).trans (e.left_inv (hs z hz))
  have han : AnalyticAt ℝ h (f x) := (h₁.inv (nz x hj)).smul h₂
  have hq : ContinuousAt q (f x) :=
    (e.continuousAt_symm (show h (f x) ∈ e.target by
      rw [inv x hj]; exact e.map_source (hs x hj))).comp han.continuousAt
  have hc' : AnalyticAt ℝ ((C x).e ∘ q) (f x) :=
    (ha.2.2 (p j) x x (hs x hj) (ha.2.1 x)).comp_of_eq han (inv x hj)
  refine ⟨q,recover x hj,hq,hc',?_,?_⟩
  · filter_upwards [h₁.continuousAt.eventually_ne (nz x hj)] with y hy
    rintro z rfl
    apply recover
    by_contra hn
    exact hy (congrArg Prod.fst ((hd j).2.2.2.2.1 _ hn))
  have gr (i : J) : Rule (f x) (fun y z => y i = a i (q y) ↔ z i = a i (q z)) := by
    have hr := (((hU i).semianalytic ha).1.chart_rule ha x).pull (ha.2.1 x)
      hq (recover x hj) hc'
    refine graph_rule hq ((ContinuousLinearMap.proj i : E →L[ℝ] V i).analyticAt _) hr
      (hd i).2.2.2.2.1 ?_
    intro hcl
    rw [recover _ hj] at hcl
    let g (z : X) := (b i z,b i z • (C (p i)).e z)
    let G := g ∘ (C x).e.symm
    have hG : AnalyticAt ℝ G ((C x).e x) := (hd i).2.2.2.2.2 _ hcl
    refine ⟨G ∘ ((C x).e ∘ q),hG.comp_of_eq hc' (congrArg (C x).e (recover x hj)),?_⟩
    have hm : q (f x) ∈ (C x).e.source := by rw [recover _ hj]; exact ha.2.1 _
    filter_upwards [hq.preimage_mem_nhds ((C x).e.open_source.mem_nhds hm)] with y hy
    intro hy'
    change a i (q y) = g ((C x).e.symm ((C x).e (q y)))
    rw [(C x).e.left_inv hy]
    exact (hd i).2.2.2.1 _ hy'
  refine (Rule.all (P := fun i (y z : E) => y i = a i (q y) ↔ z i = a i (q z)) gr).imp ?_
  intro y z ht
  exact ⟨fun hy => funext fun i => (ht i).mp (congrFun hy i),
    fun hz => funext fun i => (ht i).mpr (congrFun hz i)⟩

theorem compact_coordinates [T2Space X] (ha : RealAtlas C n) (hl : IsCompact L) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
      (_ : FiniteDimensional ℝ E) (f : X → E), Continuous f ∧ ∀ x ∈ L, Recovered C f x := by
  choose U hu _ _ hb using fun x : X => coordinate_ball_at ha x univ_mem
  obtain ⟨s,hs⟩ := hl.elim_finite_subcover (fun x => (U x : Set X)) (fun x => (U x).isOpen)
    (fun x _ => mem_iUnion.mpr ⟨x,hu x⟩)
  apply finite_coordinates (U := fun j : ↥s => (U j.val : Set X)) ha (fun i => hb _)
    (fun i => (U i.val).isOpen)
  intro x hx
  obtain ⟨i,hi,he⟩ := mem_iUnion₂.mp (hs hx)
  exact ⟨⟨i,hi⟩,he⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
