module

public import ANNS.ChapterIII.RegularVisibleDimension

/-! # ANNS III.2.96. Decomposing a holomorphic image into regular and singular images. -/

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

/-- The regular open subset, retaining all of its different dimensions. -/
def smoothOpen (T : LocRingSpC) : Opens T.space := ⟨regular T,regular_open T⟩

theorem smooth_restriction (ht : IsComplexSpace T) :
    IsComplexManifold (T.restrict (smoothOpen T)) := by
  let := ht.hausdorff
  let := ht.countable
  refine ⟨inferInstanceAs (T2Space (smoothOpen T)),
    inferInstanceAs (SecondCountableTopology (smoothOpen T)), ?_⟩
  intro z
  obtain ⟨n,hn⟩ := (show NonSingularAt T z.val from z.property)
  exact ⟨n,ModeledAt.of_open (inclusion T (smoothOpen T)) hn⟩

theorem visible_comp (g : S ⟶ T) {E : Set T.space} (he : range g.val.base = E) :
    visible h a q (T := S) (g ≫ f).val.base univ = visible h a q (T := T) f.val.base E := by
  change a.coord q '' ((f.val.base ∘ g.val.base) '' univ ∩ (a.coord q).source) = _
  rw [image_comp,image_univ,he]
  rfl

theorem regular_dim (ht : IsComplexSpace T) (hd : ∀ x, localDim T x ≤ p) :
    dimH (visible h a q (T := T) f.val.base (regular T)) ≤ ↑(p*2) := by
  let i := inclusion T (smoothOpen T)
  have he : range i.val.base = regular T := by
    ext y
    exact ⟨fun ⟨z,hz⟩ => hz ▸ (show i.val.base z ∈ regular T from z.property),
      fun hy => ⟨⟨y,hy⟩,rfl⟩⟩
  rw [← visible_comp h a q f i he]
  exact smooth_image_dim h a q (i ≫ f) (smooth_restriction ht)
    fun z => (Dimension.open_eq i z).symm.le.trans (hd _)

theorem visible_split :
    visible h a q (T := T) f.val.base univ =
      visible h a q (T := T) f.val.base (regular T) ∪
      visible h a q (T := T) f.val.base (singular T) := by
  unfold visible
  rw [← image_union,← union_inter_distrib_right,← image_union,singular_eq,union_compl_self]

theorem visible_singular (ht : IsComplexSpace T) :
    visible h a q (T := subspace T (singular T))
      ((vanishing T (singular T)).inclusionMap ≫ f).val.base univ =
      visible h a q (T := T) f.val.base (singular T) :=
  visible_comp h a q f _ ((vanishing T _).inclusion_range.trans
    (support_vanishing (SingularLocus.analytic ht)))

theorem smaller (ht : IsComplexSpace T) (hr : Reduced T)
    (hd : ∀ x, localDim T x ≤ p.succ)
    (y : (subspace T (singular T)).space) :
    localDim (subspace T (singular T)) y ≤ p := by
  have hk := ((canonical ht (SingularLocus.analytic ht)).2.1)
  obtain ⟨d,he⟩ := local_finite hk y
  have hb := (singular_drop ht hr y).trans (hd _)
  rw [he,← Nat.cast_succ] at hb
  rw [he]
  exact Nat.cast_le.mpr (Nat.le_of_succ_le_succ (Nat.cast_le.mp hb))

end ANNS.ChapterIII.RegularIntegration
