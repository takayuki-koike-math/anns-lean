module

public import ANNS.ChapterIII.BumpWeights

/-! # ANNS III.2.158. A single oriented defining function with positive tangential Levi form -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1630000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Bumping.Support

open Set Filter ComplexTangent Plurisubharmonic
open scoped Topology ContDiff
open ANNS.Convexity Jet Strict
variable {n : ℕ} {x y z : H n} {f g : H n → ℝ} {D : Set (H n)}
open Oka.Stein Oka.Grauert Oka.Transfer
open ComplexGeometry Plurisubharmonic.Space Metric
variable {X : Type} [TopologicalSpace X] {A : Functions X} {U W : Opens X}
variable {v : X → ℝ} {p : X}
open Hypersurface
variable {t r : ℝ}
variable {a : Coordinate A} {φ : H a.dim → ℝ}

/-- A single function on the whole ambient space, with the defining
    property only as a germ at the boundary. -/
structure GlobalDefiner (A : Functions X) (U : Opens X) (v : X → ℝ) : Prop where
  smooth : Smooth A v
  zero : ∀ x ∈ frontier (U : Set X), v x = 0
  side : ∀ x ∈ frontier (U : Set X), ∀ᶠ y in 𝓝 x, y ∈ U ↔ v y < 0
  levi : ∀ x ∈ frontier (U : Set X), ∃ a : Coordinate A, x ∈ a.e.source ∧
    fderiv ℝ (v ∘ a.e.symm) (a.e x) ≠ 0 ∧ Tangential (v ∘ a.e.symm) (a.e x)

namespace Piece
variable {ι : Type} [Fintype ι] (P : ι → Piece A U)

def total (x : X) := ∑ i, (P i).term x

theorem total_smooth [T2Space X] (d : Coordinates A) : Smooth A (total P) := by
  intro a z hz
  exact ContDiffAt.sum (f := fun i => (P i).term ∘ a.e.symm)
    (s := Finset.univ) fun i _ => (P i).smooth_term d _ _ hz

theorem total_zero (x : X) (hx : x ∈ frontier (U : Set X)) : total P x = 0 :=
  Finset.sum_eq_zero fun i _ => (P i).vanishes x hx

theorem total_le (j : ι) (x : X) (hx : x ∈ U) : total P x ≤ (P j).term x := by
  unfold total
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
  exact add_le_of_nonpos_left (Finset.sum_nonpos fun i _ => (P i).negative x hx)

theorem total_side {x : X} (j : ι) (h : 0 < (P j).b.cutoff x) :
    x ∈ U ↔ total P x < 0 := by
  constructor
  · intro u
    exact lt_of_le_of_lt (total_le P j x u)
      (mul_neg_of_pos_of_neg h (((P j).side x ((P j).b.localized x h.ne')).mp u))
  intro r
  by_contra g
  exact r.not_ge (Finset.sum_nonneg fun i _ => (P i).nonnegative x g)

theorem global [T2Space X] (d : Coordinates A)
    (o : ∀ x ∈ frontier (U : Set X), ∃ i, 0 < (P i).b.cutoff x) :
    GlobalDefiner A U (total P) := by
  refine ⟨total_smooth P d,total_zero P,?_,?_⟩
  · intro x hx
    obtain ⟨j,t⟩ := o x hx
    filter_upwards [((P j).b.continuous d).continuousAt.eventually (lt_mem_nhds t)] with y hy
    exact total_side _ j hy
  intro x hx
  obtain ⟨j,t⟩ := o x hx
  let L := P j
  let a := L.b.a
  obtain ⟨m,l⟩ := L.boundary _ (L.b.localized x t.ne') hx
  refine ⟨a,m.mem,?_⟩
  let c := L.b.cutoff x / 2
  have i : 0 < c := half_pos t
  have q := total_smooth P d a _ (a.e.map_source m.mem)
  apply tangential_sum m.eqn
    (fun z _ hz => (Chain.strict_at (m.smooth.of_le (by simp))).mp l z hz)
    (q.of_le (by simp)) (Eventually.of_forall fun _ hy => total_zero P _ hy) c i
  have w := (L.b.continuous d).continuousAt.eventually (lt_mem_nhds (half_lt_self t))
  filter_upwards [(a.e.tendsto_symm m.mem).eventually (m.side.and w),
    a.e.eventually_right_inverse (a.e.map_source m.mem)] with z hz ez neg
  have side : a.e.symm z ∈ U ↔ L.φ (a.e (a.e.symm z)) < 0 := hz.1
  rw [ez] at side
  apply (total_le P j _ (side.mpr neg)).trans
  change L.b.cutoff (a.e.symm z) * L.φ (a.e (a.e.symm z)) ≤ c * L.φ z
  rw [ez]
  exact mul_le_mul_of_nonpos_right (le_of_lt hz.2) neg.le

end Piece

theorem StrongBoundary.glue [T2Space X] (h : StrongBoundary A U) (d : Coordinates A)
    (k : IsCompact (closure (U : Set X))) : ∃ v, GlobalDefiner A U v := by
  let F := frontier (U : Set X)
  have z : IsCompact F := k.of_isClosed_subset isClosed_frontier frontier_subset_closure
  choose P t using fun x : F => h.piece x x.property
  obtain ⟨s,a⟩ := z.elim_finite_subcover (fun x => {y | 0 < (P x).b.cutoff y})
    (fun x => isOpen_lt continuous_const ((P x).b.continuous d))
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,show 0 < (P ⟨x,hx⟩).b.cutoff x by
      rw [show (P ⟨x,hx⟩).b.cutoff x = 1 from t ⟨x,hx⟩]; exact zero_lt_one⟩)
  refine ⟨_,Piece.global (fun i : s => P i.val) d ?_⟩
  intro x hx
  obtain ⟨i,hi,u⟩ := mem_iUnion₂.mp (a hx)
  exact ⟨⟨i,hi⟩,u⟩

end ANNS.ChapterIII.Bumping.Support
