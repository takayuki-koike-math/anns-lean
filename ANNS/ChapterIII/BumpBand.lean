module

public import ANNS.ChapterIII.BumpTheorem
public import ANNS.ChapterIII.StrongExhaustion
public import ANNS.ChapterIII.ContractionTheorem

/-! # ANNS III.2.181. Supporting polynomials along a compact band -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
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
variable {V Q : Opens X} {w : X → ℝ} {ι : Type} {P : ι → Site A}
open ComplexGeometry.AnalyticGeometry 
open ComplexGeometry.AnalyticGeometry.Contraction (sublevel)
open ComplexGeometry.AnalyticGeometry.Exhaustion (Exhausts closed_levels)
variable {a b c t : ℝ}

theorem PositiveOn.shift {B : Hess n} (h : PositiveOn B f D) (c : ℝ) :
    PositiveOn B (fun y => f y - c) D := by
  intro x hx
  refine ⟨(h _ hx).1.sub contDiffAt_const,?_⟩
  have e : (fun y => f y - c) - bilSq (correction B) =
      fun y => (f - bilSq (correction B)) y - c :=
    funext fun y => sub_right_comm _ _ _
  rw [e]
  have u : fderiv ℝ (fun y => (f - bilSq (correction B)) y - c) =
      fderiv ℝ (f - bilSq (correction B)) := funext fun _ => fderiv_sub_const _
  unfold hessian
  rw [u]
  exact (h _ hx).2

theorem Site.at_strict (d : Coordinates A) (s : CkStrictAt A 2 v p) :
    ∃ u : Site A, u.Good v ∧ u.bump p = 1 := by
  obtain ⟨q,h⟩ := d p
  obtain ⟨g,u⟩ := q.strict_coord h s
  obtain ⟨t,e,f⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((positive_near g u).and (q.e.open_target.eventually_mem (q.e.map_source h)))
  let l : Region A := ⟨q,q.e p,t,e,fun _ hz => (f hz).2⟩
  refine ⟨⟨l,hessian (v ∘ q.e.symm) (q.e p)⟩,fun _ hz => (f hz).1,?_⟩
  have i : l.cutoff (q.e.symm (q.e p)) = 1 := l.center
  rwa [q.e.left_inv h] at i

/-- The same finite collection of local supporting polynomials serves
    every level in a whole compact interval, including critical values. -/
structure Band (P : ι → Site A) (v : X → ℝ) (a b : ℝ) : Prop where
  good : ∀ i, (P i).Good v
  cover : ∀ x, v x ∈ Icc a b → ∃ i, 0 < (P i).bump x

theorem compact_band (d : Continuous v) (e : Exhausts v) (a b : ℝ) :
    IsCompact (v ⁻¹' Icc a b) :=
  (closed_levels e d b).of_isClosed_subset (isClosed_Icc.preimage d) (fun _ h => h.2)

theorem Band.choose [T2Space X] (l : Coordinates A) (d : Continuous v) (e : Exhausts v)
    (s : CkStrictOn A 2 v (v ⁻¹' Icc a b)) :
    ∃ (I : Type) (_ : Finite I) (P : I → Site A), Band P v a b := by
  let K := v ⁻¹' Icc a b
  choose S g t using fun x : K => Site.at_strict l (s x x.property)
  obtain ⟨L,r⟩ := (compact_band d e a b).elim_finite_subcover (fun x => {y | 0 < (S x).bump y})
    (fun x => isOpen_lt continuous_const ((S x).b.continuous l))
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,show 0 < (S ⟨x,hx⟩).bump x from
      (t ⟨x,hx⟩).symm ▸ zero_lt_one⟩)
  refine ⟨↥L,inferInstance,fun i => S i.val,fun i => g i.val,?_⟩
  intro x hx
  obtain ⟨j,hj,u⟩ := mem_iUnion₂.mp (r hx)
  exact ⟨⟨j,hj⟩,u⟩

end ANNS.ChapterIII.Bumping.Support
