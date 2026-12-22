module

public import ANNS.Riemann.Triangulation
public import ANNS.ChapterIII.PanelFiniteness
public import Mathlib.Topology.Compactness.SigmaCompact

/-! # A locally finite cover by coordinate discs with room to enlarge

Take finitely many charts on each compact shell of an exhaustion. Even
their doubled closed discs can be confined to prescribed neighborhoods.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

open Set Function Topology ANNS.SimplicialStars ANNS.Riemann
open scoped Classical Manifold ContDiff
namespace ANNS.ChapterIII.Triangulations.OpenCurve

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

open Metric

theorem small_disc (x : X) {V : Set X} (hV : V ∈ 𝓝 x) :
    ∃ D : DiscChart X, x ∈ D.openDisc D.radius ∧ D.closedDisc (2 * D.radius) ⊆ V := by
  let e := chartAt ℂ x
  have hx : x ∈ e.source := mem_chart_source ℂ x
  have ht : e.target ∩ e.symm ⁻¹' V ∈ 𝓝 (e x) := by
    refine Filter.inter_mem (e.open_target.mem_nhds (e.map_source hx))
      ((e.symm.continuousAt (e.map_source hx)).preimage_mem_nhds ?_)
    rwa [e.left_inv hx]
  obtain ⟨r,hr,h⟩ := nhds_basis_closedBall.mem_iff.mp ht
  have he : closedBall (e x) (2 * (r/2)) ⊆ e.target ∩ e.symm ⁻¹' V := by
    rw [two_mul,add_halves]
    exact h
  let D : DiscChart X := ⟨e,chart_mem_atlas ℂ x,e x,r/2,half_pos hr,he.trans inter_subset_left⟩
  exact ⟨D,⟨e x,mem_ball_self (half_pos hr),e.left_inv hx⟩,
    image_subset_iff.mpr (he.trans inter_subset_right)⟩

structure Cover (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X] (V : X → Set X) where
  I : Type
  rank : I ↪ ℕ
  disk : I → DiscChart X
  small : ∀ i, ∃ x, (disk i).closedDisc (2 * (disk i).radius) ⊆ V x
  cover : ∀ x, ∃ i, x ∈ (disk i).openDisc (disk i).radius
  finite_near : LocallyFinite (fun i => (disk i).closedDisc (2 * (disk i).radius))

variable [T2Space X] [WeaklyLocallyCompactSpace X] [SigmaCompactSpace X]

theorem small_cover {V : X → Set X} (hV : ∀ x, V x ∈ 𝓝 x) : Nonempty (Cover X V) := by
  let K := (CompactExhaustion.choice X).shiftr
  let L := fun n => K (n+1) \ interior (K n)
  let B := fun n => (K (n-1))ᶜ
  have hzero : K 0 = ∅ := rfl
  have hB (n : ℕ) (x : ↥(L n)) : B n ∈ 𝓝 x.val := by
    apply (K.isClosed _).isOpen_compl.mem_nhds
    cases n with
    | zero => simp [hzero]
    | succ n => exact fun hx => x.property.2 (K.subset_interior_succ n hx)
  choose D hd hb using fun n (x : ↥(L n)) =>
    small_disc x.val (Filter.inter_mem (hV x.val) (hB n x))
  have hl (n : ℕ) : IsCompact (L n) :=
    (K.isCompact (n+1)).inter_right isOpen_interior.isClosed_compl
  choose t ht using fun n => (hl n).elim_finite_subcover
    (fun i => (D n i).openDisc (D n i).radius)
    (fun i => (D n i).isOpen_openDisc (D n i).radius_le_double)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hd n _⟩)
  let I := Σ n, ↥(t n)
  have : Countable I := by unfold I; infer_instance
  obtain ⟨r,hr⟩ := Countable.exists_injective_nat I
  refine ⟨⟨I,⟨r,hr⟩,fun i => D i.1 i.2.val,?_,?_,?_⟩⟩
  · intro i
    exact ⟨i.2.val.val,(hb i.1 i.2.val).trans inter_subset_left⟩
  · intro x
    have hex := K.exists_mem x
    have he := Nat.find_spec hex
    have hm : ∀ m < Nat.find hex, x ∉ K m := fun m h => Nat.find_min hex h
    cases h : Nat.find hex with
    | zero => rw [h,hzero] at he; exact he.elim
    | succ n =>
      rw [h] at he hm
      obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp (ht n ⟨he,fun hx => hm n n.lt_succ_self (interior_subset hx)⟩)
      exact ⟨⟨n,i,hi⟩,hx⟩
  · have hlf : LocallyFinite B := by
      intro x
      obtain ⟨m,hm⟩ := K.exists_mem x
      refine ⟨_,isOpen_interior.mem_nhds (K.subset_interior_succ m hm),(finite_lt_nat (m+2)).subset ?_⟩
      rintro n ⟨y,hy,hy'⟩
      change n < m+2
      by_contra! hn
      exact hy (K.subset (show m+1 ≤ n-1 by omega) (interior_subset hy'))
    exact PanelGluing.finite_over (J := fun n => ↥(t n)) hlf
      fun i => (hb i.1 i.2.val).trans inter_subset_right

end ANNS.ChapterIII.Triangulations.OpenCurve
