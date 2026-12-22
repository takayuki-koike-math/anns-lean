module

public import ANNS.ChapterIII.ChowReducedImage
public import ANNS.ChapterIII.ProjectiveFormPullback
public import ANNS.ChapterIII.AdjunctionImmersion

/-! # ANNS v1.2, p. 511. The Kähler form of a nonsingular projective complex space

The structure sheaf on the original space determines its atlas. The hypothesis
on stalks supplies the immersion used in pulling back the Fubini–Study form.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry.Chow

open ANNS.ChapterII ANNS.ChapterII.Ringed Set ComplexTangent
open HolBundle.Presentation ProjectiveAtlas ProjectiveMetric
open AnalyticGeometry Bidegree
open scoped Classical Topology

variable {n m : ℕ} {X : LocRingSpC}
  {f : X ⟶ target n}

theorem immersion (h : IsComplexManifold X) (hf : ProperEmbedding f) :
    h.chart.atlas.Immersion (standard n) f.val.base := by
  let e : h.chart.atlas.object ≅ X := Reconstruction.iso h.chart.patches
  have he := precompose e hf
  exact Adjunction.immersion_of_stalks (X := TopCat.of (Space n)) (Y := X.space.toTopCat)
    (A := standard n) (B := h.chart.atlas) (e.hom ≫ f) he.surjective

abbrev hyperplane (h : IsComplexManifold X) (hf : ProperEmbedding f) :=
  Induced.line (F := f.val.base) (immersion h hf)

def pullback (h : IsComplexManifold X) (hf : ProperEmbedding f) :
    (hyperplane h hf).data.RealForms ⊤ 2 :=
  Induced.form (F := f.val.base) (immersion h hf)

/-- Positive and closed in all local dimensions, with no purity requirement. -/
theorem kahler_form (h : IsComplexManifold X) (hf : ProperEmbedding f) :
    (hyperplane h hf).data.realD ⊤ 2 (pullback h hf) = 0 ∧
    ∀ (a : (hyperplane h hf).data.Display) x, x ∈ a.base →
      Fundamental.Positive (realAt (pullback h hf) a x) :=
  ⟨Induced.closed (F := f.val.base) (immersion h hf),
    fun a _ hx ↦ Induced.form_positive (F := f.val.base) (immersion h hf) a hx⟩

def metric (h : IsComplexManifold X) (hf : ProperEmbedding f) (b : PureDim X m) :
    Fundamental.Metric ((pure_iff h.chart).mp b) :=
  Induced.normalized (F := f.val.base) (immersion h hf) _

theorem kahler (h : IsComplexManifold X) (hf : ProperEmbedding f) (b : PureDim X m) :
    (metric h hf b).Kahler ∧
    ∀ x, (metric h hf b).form.val x = realAt (pullback h hf)
      (HolBundle.Presentation.Metric.center (hyperplane h hf).data
        ((pure_iff h.chart).mp b) x).val x :=
  ⟨Induced.normalized_kahler (F := f.val.base) (immersion h hf) _,
    Induced.normalized_form (F := f.val.base) (immersion h hf) _⟩

theorem Projective.kahler (p : Projective X) (h : IsComplexManifold X) (b : PureDim X m) :
    ∃ g : Fundamental.Metric ((pure_iff h.chart).mp b), g.Kahler := by
  obtain ⟨n,f,hf⟩ := p
  exact ⟨metric h hf b,(Chow.kahler h hf b).1⟩

end ANNS.ChapterIII.ComplexGeometry.Chow
