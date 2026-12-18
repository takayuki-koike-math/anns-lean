module

public import Oka.AnalyticSpaceSplitMap
public import Oka.SplitExtensionBijection
public import Oka.AnalyticSpaceSteinUniversal
public import Oka.AnalyticSpaceGrauert

/-! For a Stein projection the middle space of the split extension is the base extended by the actual direct image module. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart SplitExtension


namespace Split
variable {W X Y Z : AnalyticSpace}
variable {M M' : SheafOfModules.{0} X.R} {N N' : SheafOfModules.{0} Y.R}
variable (m : Coherent X.R M) (m' : Coherent X.R M') (n : Coherent Y.R N) (n' : Coherent Y.R N')

variable (f : X ⟶ Y) (u : N ⟶ push f.lift.σ M)

theorem stein_iff :
    SteinProjection (map m n f u) ↔ SteinProjection f ∧ IsIso u := by
  rw [module_iso_iff]
  constructor
  · intro h
    have a (U : Opens Y) := (bijective f.lift u U).mp (h.sections U)
    exact ⟨⟨h.proper,(Evaluated.iso_iff _).mpr fun U => (a U).1⟩,fun U => (a U).2⟩
  rintro ⟨h,k⟩
  exact ⟨h.proper,(Evaluated.iso_iff _).mpr fun U =>
    (bijective f.lift u U).mpr ⟨h.sections U,k U⟩⟩

include m in
theorem direct_coherent (h : IsProperMap f.base) :
    Coherent Y.R (push f.lift.σ M) :=
  coherent_via_iso (zeroth f.lift.σ M).symm (grauert f h m 0)

abbrev middle (m : Coherent X.R M) (f : X ⟶ Y) (h : IsProperMap f.base) :=
  space (direct_coherent m f h)

def first (m : Coherent X.R M) (f : X ⟶ Y) (h : IsProperMap f.base) : space m ⟶ middle m f h :=
  map m (direct_coherent m f h) f (𝟙 _)

theorem first_proj (h : IsProperMap f.base) :
    first m f h ≫ proj (direct_coherent m f h) = proj m ≫ f :=
  map_proj m _ f _

theorem first_stein (h : SteinProjection f) : SteinProjection (first m f h.proper) :=
  (stein_iff m (direct_coherent m f h.proper) f (𝟙 _)).mpr ⟨h,inferInstance⟩

theorem factorization (h : SteinProjection f) :
    IsSteinFactorization (proj m ≫ f) (first m f h.proper)
      (proj (direct_coherent m f h.proper)) :=
  ⟨first_proj m f h.proper,first_stein m f h,proper _,Layers.finite_id⟩
end Split
end Oka.Grauert.AnalyticSpace
