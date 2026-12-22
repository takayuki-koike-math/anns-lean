module

public import ANNS.ChapterIII.SteinQuadratic
public import ANNS.ChapterIII.SteinFiniteSet
public import ANNS.ChapterIII.ExceptionalNeighbourhoods

/-! # ANNS III.2.188. Stein sublevel sets near isolated quadratic minima -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Exhaustion

open Set Filter ComplexTangent Plurisubharmonic Plurisubharmonic.Space
open scoped Topology ComplexConjugate ContDiff
open Oka.Stein Oka.Grauert
variable {X : Type} [TopologicalSpace X] {A : Functions X} {n : ℕ}
variable {x : X} {v : X → ℝ} {Z : Set X} {U V : Opens X}
open Oka.Transfer Oka.Grauert.AnalyticSpace Contraction

/-- Disjoint coordinate neighbourhoods on which the equality of germs
    giving the quadratic form holds as an equality of functions. -/
theorem quadratic_charts [T2Space X] (d : Z.Finite) (q : ∀ x ∈ Z, QuadraticAt A v x) :
    ∃ U : Z → Opens X, (∀ i, i.val ∈ U i) ∧
      (∀ i j x, x ∈ U i → x ∈ U j → i = j) ∧
      ∀ i, ∃ a : Plurisubharmonic.Space.Patch A i.val, U i ≤ a.base ∧
        ∀ y ∈ U i, v y = distanceSq (a.j i.val) (a.j y) := by
  obtain ⟨N,h,e⟩ := d.t2_separation
  choose a t using fun i : Z => q i.val i.property
  choose B l o m using fun i : Z => mem_nhds_iff.mp
    (show {y | v y = distanceSq ((a i).j i.val) ((a i).j y)} ∈ 𝓝 i.val from t i)
  let U (i : Z) : Opens X := (⟨N i.val,(h i.val).2⟩ ⊓ (a i).base) ⊓ ⟨B i,o i⟩
  exact ⟨U,fun i => ⟨⟨(h _).1,(a i).mem⟩,m i⟩,
    fun i j y hi hj => Subtype.ext (e.elim_set i.property j.property y hi.1.1 hj.1.1),
    fun i => ⟨a i,fun _ hy => hy.1.2,fun _ hy => l i hy.2⟩⟩

variable {I : Type} {B : I → Opens X} {W : Opens X}
    {ε : ℝ} (c : Continuous v)

/-- On a disjoint covering, a compact lower level remains compact in
    each chart even if the chart has a boundary in the ambient space. -/
theorem component_compact (i : I) (a : Exhausts v)
    (l : ∀ y, v y ≤ ε → ∃ j, y ∈ B j)
    (b : ∀ i j y, y ∈ B i → y ∈ B j → i = j)
    {t : ℝ} (h : t < ε) :
    IsCompact {z : ↥(sublevel c ε ⊓ B i) | v z.val ≤ t} := by
  let L : Opens X := ⨆ j : {j // i ≠ j}, B j.val
  apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
  have r : Subtype.val '' {z : ↥(sublevel c ε ⊓ B i) | v z.val ≤ t} =
      {x | v x ≤ t} ∩ (L : Set X)ᶜ := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      refine ⟨hz,fun k => ?_⟩
      obtain ⟨j,hj⟩ := (show ∃ j : {j // i ≠ j}, z.val ∈ B j.val from Opens.mem_iSup.mp k)
      exact j.property (b i j.val z.val z.property.2 hj)
    · rintro ⟨hx,hx'⟩
      have u : v x < ε := lt_of_le_of_lt hx h
      obtain ⟨j,hj⟩ := l x u.le
      have eq : i = j := Classical.byContradiction fun z =>
        hx' (Opens.mem_iSup.mpr ⟨⟨j,z⟩,hj⟩)
      subst j
      exact ⟨⟨x,u,hj⟩,hx,rfl⟩
  rw [r]
  exact (closed_levels a c t).inter_right L.isOpen.isClosed_compl

theorem component_stein (i : I) (u : 0 < ε) (a : Exhausts v)
    (l : ∀ y, v y ≤ ε → ∃ j, y ∈ B j)
    (b : ∀ i j y, y ∈ B i → y ∈ B j → i = j)
    (m : x ∈ B i) (z : v x = 0)
    (p : Plurisubharmonic.Space.Patch A x) (e : B i ≤ p.base)
    (g : ∀ y ∈ B i, v y = distanceSq (p.j x) (p.j y)) :
    SteinOpen A (sublevel c ε ⊓ B i) := by
  let V := sublevel c ε ⊓ B i
  have r : x ∈ V := ⟨z.trans_lt u,m⟩
  let j (y : V) := p.j y.val
  have k : Presentation (onOpen A V) j := (p.cut (inf_le_right.trans e) r).pres
  have t (y : V) : distanceSq (p.j x) (j y) = v y.val := (g y.val y.property.2).symm
  refine quadratic_stein k _ u (fun y => (t y).trans_lt y.property.1) ?_
  intro s hs
  simp_rw [t]
  exact component_compact c i a l b hs

theorem disjoint_levels {Y : AnalyticSpace} {D : Set Y} {f : Y → ℝ}
    (d : D.Finite) (r : Continuous f) (a : Exhausts f)
    (q : ∀ x ∈ D, QuadraticAt Y.A f x) (z : ∀ x ∈ D, f x = 0) :
    ∃ L : Opens Y, D ⊆ L ∧ ∀ ε : ℝ, 0 < ε → {x | f x ≤ ε} ⊆ L →
      SteinOpen Y.A (sublevel r ε) := by
  obtain ⟨B,m,b,w⟩ := quadratic_charts d q
  refine ⟨iSup B,fun x hx => Opens.mem_iSup.mpr ⟨⟨x,hx⟩,m _⟩,?_⟩
  intro ε u h
  let := d.to_subtype
  let W := sublevel r ε
  let V (i : D) := W ⊓ B i
  let P (i : D) := Open.down W (V i)
  have l (x : Y) (hx : f x ≤ ε) : ∃ i, x ∈ B i := Opens.mem_iSup.mp (h hx)
  have t (i : D) : i.val ∈ W := (z _ i.property).trans_lt u
  have g (i : D) : SteinOpen Y.A (V i) := by
    obtain ⟨p,e,s⟩ := w i
    exact component_stein r i u a l b (m i) (z _ i.property) p e s
  have o (i : D) := Presentation.down_stein (show V i ≤ W from inf_le_left) (g i)
  have k (x : W) : ∃ i, x ∈ P i := by
    obtain ⟨i,hx⟩ := l x.val (show f x.val < ε from x.property).le
    exact ⟨i,x.property,hx⟩
  let : LocallyCompactSpace W := (OpenPart.space (X := Y) W).compact_neighbourhoods
  exact ProjectionCharts.disjoint_stein k (fun i j y hi hj => b i j y.val hi.2 hj.2)
    o (OpenPart.space (X := Y) W).atlas (fun i => ⟨⟨i.val,t i⟩,t i,m i⟩)

open ANNS.ChapterII ANNS.ChapterII.Ringed Potentials

theorem Normalized.stein_levels {T : LocRingSpC} {k : IsComplexSpace T}
    {D : Set T.space} {w : T.space → ℝ} (g : Normalized k D w)
    (d : D.Finite) (q : ∀ y ∈ D, QuadraticAt (base k) w y) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ →
      SteinSpace (T.restrict (sublevel g.continuous ε)) := by
  let Y := OkaSpace.analytic k
  obtain ⟨L,l,r⟩ := disjoint_levels (Y := Y) d g.continuous g.exhausts q
    (fun y hy => (g.zero y).mpr hy)
  obtain ⟨δ,m,p⟩ := g.cofinal l
  exact ⟨δ,m,fun ε a b =>
    Exceptional.native_stein (OpenPart.space (X := Y) (sublevel g.continuous ε))
      (r ε a (p ε b))⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Exhaustion
