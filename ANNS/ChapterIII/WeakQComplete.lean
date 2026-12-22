module

public import ANNS.ChapterIII.QConvexExhaustion
public import ANNS.ChapterIII.QConvexScalar

/-! # ANNS III.2.151. Flattening a compact exceptional set and equivalence for weak q-convexity -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1730000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.QConvexity

open ComplexTangent Plurisubharmonic Plurisubharmonic.Strict Plurisubharmonic.Space Set Filter
open scoped ContDiff Topology ComplexOrder
open Oka.Stein
variable {n m k q : ℕ} {s : Strength} {S T : Set (H n)} {f g : H n → ℝ} {z : H n}
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Functions X} {B : Functions Y} {x : X} {u : X → ℝ} {W : Set X}
open ANNS.ChapterII.Ringed ComplexGeometry ComplexGeometry.AnalyticGeometry
variable {C : Atlas X} {D : Atlas Y} {a : ComplexGeometry.Chart X} {b : ComplexGeometry.Chart Y}
variable {R : LocRingSpC} {v : R.space → ℝ} {U : Set R.space}
open Potentials Exhaustion
variable {K : Set R.space} {a : IsComplexSpace R}

theorem post_exhausts {χ : ℝ → ℝ} (e : Exhausts u) (l : Tendsto χ atTop atTop) :
    Exhausts (χ ∘ u) := by
  intro c
  obtain ⟨t,j⟩ := eventually_atTop.1 (l.eventually (eventually_ge_atTop c))
  exact (e t).of_isClosed_subset isClosed_closure
    (closure_mono (fun x h => lt_of_not_ge (fun b => (not_le.mpr h) (j (u x) b))))

theorem smooth_post {χ : ℝ → ℝ} (e : CkOn A ∞ u W) (c : ContDiff ℝ ∞ χ) :
    CkOn A ∞ (χ ∘ u) W :=
  fun x hx => Extends.map (e x hx) χ (Q := Space.smooth ∞)
    fun _ _ _ p => c.comp_contDiffOn p

theorem flatten (p : 1 ≤ q) (d : CkOn (base a) ∞ v univ)
    (e : Exhausts v) (k : IsCompact K) (l : On (base a) .weak q v Kᶜ) :
    ∃ c : ℝ, (∀ x ∈ K, v x < c) ∧
      CkOn (base a) ∞ (Flatten.cut c ∘ v) univ ∧ Exhausts (Flatten.cut c ∘ v) ∧
      On (base a) .weak q (Flatten.cut c ∘ v) univ := by
  have b : Continuous v := continuous_iff_continuousAt.mpr (fun _ => CkAt.cont (d _ trivial))
  obtain ⟨B,hB⟩ := k.bddAbove_image b.continuousOn
  let c := B + 1
  have hc (x : R.space) (i : x ∈ K) : v x < c :=
    (hB (mem_image_of_mem v i)).trans_lt (lt_add_one _)
  refine ⟨c,hc,smooth_post d (Flatten.smooth c),post_exhausts e (Flatten.unbounded c),?_⟩
  intro x _
  by_cases i : x ∈ K
  · obtain ⟨b'⟩ := patch_exists a x
    apply Extends.congr (constant_at b' p 0)
    filter_upwards [b.continuousAt.eventually (gt_mem_nhds (hc x i))] with y hy
    exact (Flatten.flat (le_of_lt hy)).symm
  exact flatten_at c (l x i)

/-- Equivalence after the smooth scalar composition in III.2.151. -/
theorem weak_iff (a : IsComplexSpace R) (p : 1 ≤ q) :
    QConvex a .weak q ↔ QComplete a .weak q := by
  refine ⟨?_,QComplete.convex⟩
  rintro ⟨v,d,e,K,k,l⟩
  obtain ⟨c,_,j,i,t⟩ := flatten p d e k l
  exact ⟨Flatten.cut c ∘ v,j,i,t⟩

theorem weak_complete_of_strong (p : 1 ≤ q) (e : QConvex a .strong q) :
    QComplete a .weak q :=
  (weak_iff a p).mp e.weak

theorem compact_weak (a : IsComplexSpace R) [CompactSpace R.space] (p : 1 ≤ q) :
    QComplete a .weak q := by
  refine ⟨fun _ => 0,?_,?_,?_⟩
  · intro x _
    obtain ⟨b⟩ := patch_exists a x
    exact ⟨b,univ,fun _ => 0,isOpen_univ,trivial,contDiffOn_const,EventuallyEq.rfl⟩
  · exact fun _ => isClosed_closure.isCompact
  intro x _
  obtain ⟨b⟩ := patch_exists a x
  exact constant_at b p 0

end ANNS.ChapterIII.QConvexity
