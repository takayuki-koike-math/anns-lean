module

public import ANNS.ChapterIII.CupRetractSimplex

/-! # Uniform chart and open-cover control for retracted simplices

The radius works in all dimensions at once. Labels are assigned to the
retracted points and therefore agree even when ambient vertices differ.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000

open Set Function TopologicalSpace
open ANNS.SimplexCurrents
namespace ANNS.ChapterIII.IntersectionCup.SmoothRetract
open ComplexGeometry ComplexGeometry.HolBundle ComplexGeometry.HolBundle.Presentation
open Dolbeault.ScalarForms ChartedSubdivision

variable {M : TopCat.{0}} {A : Atlas M} {n : ℕ} {b : A.Pure n}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (R : SmoothRetract b E) [CompactSpace M]

theorem uniform_display {V : M → Set M} (ho : ∀ x, IsOpen (V x)) (hc : ∀ x, x ∈ V x) :
    ∃ r : ℝ, 0 < r ∧ ∀ y ∈ range R.emb, ∃ (a : (line A).Display) (x : M),
      Metric.ball y r ⊆ R.domain ∩ R.ret ⁻¹' ((a.base : Set M) ∩ V x) := by
  choose a ha using (line A).displays_cover
  let U (x : M) := R.domain ∩ R.ret ⁻¹' (((a x).base : Set M) ∩ V x)
  have hu (x : M) : IsOpen (U x) := R.continuousOn_ret.isOpen_inter_preimage
    R.isOpen ((a x).base.isOpen.inter (ho x))
  have he : range R.emb ⊆ ⋃ x, U x := by
    rintro _ ⟨x,rfl⟩
    refine mem_iUnion.mpr ⟨x,R.mem x,?_⟩
    change R.ret (R.emb x) ∈ ((a x).base : Set M) ∩ V x
    rw [R.left]
    exact ⟨ha x,hc x⟩
  obtain ⟨r,hr,h⟩ := lebesgue_number_lemma_of_metric (isCompact_range R.continuous_emb) hu he
  refine ⟨r,hr,fun y hy => ?_⟩
  obtain ⟨x,hx⟩ := h y hy
  exact ⟨a x,x,hx⟩

theorem uniform_good :
    ∃ r : ℝ, 0 < r ∧ ∀ y ∈ range R.emb, ∀ {p : ℕ} {v : Fin (p+1) → E},
      (∀ i, v i ∈ Metric.ball y r) → R.Good v := by
  obtain ⟨r,hr,h⟩ := R.uniform_display (V:=fun _ => univ) (fun _ => isOpen_univ)
    (fun _ => mem_univ _)
  refine ⟨r,hr,fun y hy p v hv => ?_⟩
  obtain ⟨a,_,ha⟩ := h y hy
  exact R.good_of_ball a (fun _ hz => ⟨(ha hz).1,(ha hz).2.1⟩) hv

theorem uniform_small [T2Space M] {I : Type} (B : I → Opens M) (hB : iSup B = ⊤) :
    ∃ (r : ℝ) (l : M → I), 0 < r ∧ ∀ y ∈ range R.emb, ∀ {p : ℕ} {v : Fin (p+1) → E},
      (∀ i, v i ∈ Metric.ball y r) → R.Good v ∧
        ∀ i, Fits (R.param v) (B (l (R.ret (v i)))) := by
  obtain ⟨V,l,ho,hc,hs⟩ := star_cover B hB
  obtain ⟨r,hr,h⟩ := R.uniform_display ho hc
  refine ⟨r,l,hr,fun y hy p v hv => ?_⟩
  obtain ⟨a,x,ha⟩ := h y hy
  refine ⟨R.good_of_ball a (fun _ hz => ⟨(ha hz).1,(ha hz).2.1⟩) hv,?_⟩
  intro i z hz
  exact hs x _ (ha (hv i)).2.2 (ha (blend_mem_ball hv hz)).2.2

end ANNS.ChapterIII.IntersectionCup.SmoothRetract
