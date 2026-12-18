module

public import Oka.GlobalZerosFinite

/-! Evaluation ideals in a holomorphically convex space are finitely generated maximal ideals. No bound on the embedding dimension is needed. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.GlobalZeros
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing Stein.Thickening _root_.Oka.Grauert.Nullstellensatz
variable {X : Type} [TopologicalSpace X] {A : Functions X}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable (H : Convexity.Convex A) (a : Atlas A)

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] in
theorem point_maximal (a : Atlas A) (x : X) : (pointIdeal A x).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (fun z => ⟨a.scalars z,a.ev_scalars z _⟩)

include H a
theorem point_finite (x : X) : (pointIdeal A x).FG := by
  obtain ⟨l,c,B,u,b,h,_,onto,_,i⟩ := Convexity.reduction H a
  let z := Convexity.point A x
  let I := zeroIdeal (unthick B) {z}
  have t : I.FG := finite_zero (unthick B) b h h.structure_coherent
    (b.analytic_finite (finite_singleton z)) isCompact_singleton
  have e : Ideal.map (pullRing u) I = pointIdeal A x := by
    refine le_antisymm (Ideal.map_le_iff_le_comap.mpr ?_) ?_
    · intro g hg
      change A.val (pullRing u g) x = 0
      rw [pull_value]
      exact hg _ rfl
    intro f hf
    obtain ⟨s,rfl⟩ := (pull_bijective u (SteinFactor.full_of_iso u onto)).2 f
    apply Ideal.mem_map_of_mem
    intro y hy
    have eq : y = z := hy
    change B.val s y = 0
    rw [eq]
    exact (pull_value u s x).symm.trans hf
  obtain ⟨n,s,hf⟩ := Submodule.fg_iff_exists_fin_generating_family.mp t
  change Ideal.span (Set.range s) = I at hf
  rw [← e,← hf,Ideal.map_span]
  exact Submodule.fg_span ((finite_range s).image _)

theorem finitely_generated_zero (I : Ideal A.Global) (hi : I.FG) (ne : I ≠ ⊤) :
    (locus I).Nonempty := by
  obtain ⟨l,c,B,u,b,h,_,onto,_,i⟩ := Convexity.reduction H a
  obtain ⟨n,s,e⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hi
  change ideal s = I at e
  choose t ht using fun j =>
    (pull_bijective u (SteinFactor.full_of_iso u onto)).2 (s j)
  by_contra hn
  have k : zeroSet (unthick B) t = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨x,rfl⟩ := onto y
    apply hn
    refine ⟨x,(in_locus I x).mpr ?_⟩
    rw [← e]
    apply Ideal.span_le.mpr
    rintro _ ⟨j,rfl⟩
    change A.val (s j) x = 0
    rw [← ht,pull_value]
    exact hy j
  obtain ⟨a,ha⟩ := (bezout_iff (unthick B) b t h h.structure_coherent).mpr k
  apply ne
  rw [← e]
  apply (Ideal.eq_top_iff_one _).mpr
  refine Ideal.mem_span_range_iff_exists_fun.mpr ⟨fun j => pullRing u (a j),?_⟩
  simpa only [map_sum,map_mul,map_one,ht] using congrArg (pullRing u) ha

theorem geometric (I : Ideal A.Global) (m : I.IsMaximal) :
    I.FG ↔ ∃ x : X, I = pointIdeal A x := by
  constructor
  · intro h
    obtain ⟨x,hx⟩ := finitely_generated_zero H a I h m.ne_top
    exact ⟨x,m.eq_of_le (point_maximal a x).ne_top ((in_locus I x).mp hx)⟩
  rintro ⟨x,rfl⟩
  exact point_finite H a x
end Oka.Grauert.GlobalZeros
