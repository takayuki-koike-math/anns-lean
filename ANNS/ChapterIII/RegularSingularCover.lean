module

public import ANNS.ChapterIII.RegularBufferedZone

/-! # ANNS III.2.96. A finite ball cover of the singular set with controlled double balls. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2270000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.RegularIntegration

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open ANNS.ChapterIII ComplexGeometry
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules
open ComplexGeometry.AnalyticGeometry
open LocalCoordinates
open ComplexGeometry.AnalyticGeometry.Integration
open Reduction Modification Resolution Dimension LocRingSpC
attribute [local instance] OpenLift.incl_open
open scoped ENat
variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k p q : ℕ}
    {A B : Set R.space} {D : Opens (H n)}
open scoped ENNReal NNReal
open MeasureTheory MeasureTheory.Measure Metric
variable (h : IsComplexManifold R) (a : h.chart.atlas.Pure n) (q : R.space)
    {S : LocRingSpC} (f : T ⟶ R)
variable {h a} (Z : Zone h a A p) {c : H n} {r : ℝ}

namespace Zone

/-- The doubled balls stay inside the compact region where both the mass
estimate and the coefficient bounds are uniform. -/
structure Balls (ι : Type) where
  center : ι → H n
  radius : ι → ℝ
  pos : ∀ i, 0 < radius i
  small : ∀ i, radius i ≤ 1
  inside : ∀ i, closedBall (center i) (2 * radius i) ⊆ Z.tile

namespace Balls

variable {Z} {ι : Type} (B : Z.Balls ι)

def inner (i : ι) := ball (B.center i) (B.radius i)
def outer (i : ι) := closedBall (B.center i) (2 * B.radius i)

theorem nested (i : ι) : B.inner i ⊆ B.outer i :=
  ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [B.pos i]))

theorem inner_inside (i : ι) : B.inner i ⊆ Z.tile := (B.nested i).trans (B.inside i)

def Covers (D : Set R.space) : Prop := D ⊆ ⋃ i, Z.patch (B.inner i)

end Balls

namespace Buffered

variable {Z : Zone h a A p.succ} {K : Set R.space} (Hc : Z.Buffered K)

include Hc in
theorem cover (ha : AnalyticSubset R A) (hp : ∀ z, localDim (subspace R A) z = p.succ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Finset ℕ) (B : Z.Balls s),
      B.Covers (K ∩ singularPart R A) ∧ (∑ i, B.radius i ^ (p*2+1)) < ε := by
  let e := a.coord Z.center
  have hs : K ⊆ e.source := Hc.inside.trans (Z.patch_inside (Subset.rfl))
  let D := e '' (K ∩ singularPart R A)
  have hd : IsCompact D := (Hc.compact.inter_right (singularPart_closed R A)).image_of_continuousOn
    (e.continuousOn.mono (inter_subset_left.trans hs))
  have hn : Measure.hausdorffMeasure (↑(p*2+1) : ℝ) D = 0 :=
    measure_mono_null (image_mono (show K ∩ singularPart R A ⊆ singularPart R A ∩ e.source
      from fun _ hy => ⟨hy.2,hs hy.1⟩))
      (singular_null h a Z.center ha (fun z => (hp z).le))
  obtain ⟨s,c,r,hr,hb,ht⟩ := small_balls (Nat.succ_pos (p*2)) hn hd
    (lt_min (half_pos Hc.pos) zero_lt_one) hε
  have hsize (i) := lt_min_iff.mp (hr i).2.2
  let B : Z.Balls s := ⟨c,r,fun i => (hr i).2.1,fun i => (hsize i).2.le,
    fun i => (closedBall_subset_closedBall (show 2 * r i ≤ Hc.margin by
      linarith [(hsize i).1])).trans (Hc.thick _ (image_mono inter_subset_left (hr i).1))⟩
  refine ⟨s,B,?_,ht⟩
  intro y hy
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hb (mem_image_of_mem e hy))
  exact mem_iUnion.mpr ⟨i,_,hi,e.left_inv (hs hy.1)⟩

end Buffered
end Zone

end ANNS.ChapterIII.RegularIntegration

