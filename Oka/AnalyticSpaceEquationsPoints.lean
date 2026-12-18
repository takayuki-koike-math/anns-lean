module

public import Oka.AnalyticSpaceEquationsModel

/-! The underlying topology of a local model is exactly the ordinary zero locus, with stalks described by quotient rings. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.LocalModel
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein StalkRing RegularSequence SteinFactor Coordinates
variable (D : LocalModel)

def zeros : Set (D.I → ℂ) :=
  {z | z ∈ D.U ∧ ∀ j, D.equation j z = 0}

def base (p : D.space) : D.I → ℂ := (D.ideal.inclusion.base p).val.val

theorem embedding : Topology.IsEmbedding D.base :=
  Topology.IsEmbedding.subtypeVal.comp
    (Topology.IsEmbedding.subtypeVal.comp D.ideal.immersion.closed.isEmbedding)

theorem range : Set.range D.base = D.zeros := by
  ext z
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨(D.ideal.inclusion.base p).property,(D.zero_iff _).mp p.property⟩
  rintro ⟨hz,h⟩
  let x : D.ambient := ⟨point z,hz⟩
  exact ⟨(⟨x,(D.zero_iff x).mpr h⟩ : D.ideal.locus),rfl⟩

def homeo : D.space ≃ₜ D.zeros :=
  D.embedding.toHomeomorph.trans (Homeomorph.setCongr D.range)

theorem homeo_apply (p : D.space) : (D.homeo p).val = D.base p := rfl

def quotient (p : D.space) :
    (D.ambient.LocalRing (D.ideal.inclusion.base p) ⧸
      spanGerms D.sections (D.ideal.inclusion.base p)) ≃+* D.space.LocalRing p :=
  quotientGerms D.sections p

theorem quotient_mk (p : D.space) (v : D.ambient.LocalRing (D.ideal.inclusion.base p)) :
    D.quotient p (Ideal.Quotient.mk _ v) = D.ideal.inclusion.stalkMap p v :=
  quotientGerms_mk D.sections p v
end Oka.Grauert.AnalyticSpace.LocalModel
