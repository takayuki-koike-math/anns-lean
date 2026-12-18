module

public import Oka.AnalyticSpaceProjectionMultiply
public import Oka.AnalyticSpaceSplitStein
public import Oka.CoherentMaps

/-! Coherence of the tensor product via projection from a split square-zero extension and a direct summand. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan ComplexStalk StalkModule


namespace Tensor
variable {W X Y Z : AnalyticSpace} {U V : Opens X}
variable {M N P L M' N' : SheafOfModules.{0} X.R}

open ProperImage

theorem retract (i : M ⟶ P) (r : P ⟶ M) (a : i ≫ r = 𝟙 M) (p : Coherent X.R P) :
    Coherent X.R M := by
  have b : Mono (i ≫ r) := a.symm ▸ inferInstanceAs (Mono (𝟙 M))
  have c : Epi (i ≫ r) := a.symm ▸ inferInstanceAs (Epi (𝟙 M))
  have := mono_of_mono i r
  exact coherent_of_mono X.R i (Grauert.finite_epi r (epi_of_epi i r) p.1) p

theorem finite_split (m : Coherent X.R M) : FiniteOver (Split.proj m).base where
  finite := Split.finite m
  closed x D h := ⟨D,h ⟨x,rfl⟩,le_rfl⟩

abbrev into (m : Coherent X.R M) : M ⟶ directStructure (Split.proj m) :=
  SplitExtension.nilIn X.T M

abbrev back (m : Coherent X.R M) : directStructure (Split.proj m) ⟶ M :=
  SplitExtension.nilOut X.T M

theorem into_back (m : Coherent X.R M) : into m ≫ back m = 𝟙 M := by
  ext U
  rfl

theorem coherent_algebra (f : Y ⟶ X) (h : IsProperMap f.base) (e : FiniteOver f.base)
    (n : Coherent X.R N) : Coherent X.R (obj (directStructure f) N) := by
  have := Projection.multiply_iso f N e
  exact coherent_via_iso (asIso (Projection.multiply f (Ringed.unit f.lift.σ N)))
    (Split.direct_coherent (BaseChange.coherent_pull f n) f h)

theorem coherent (m : Coherent X.R M) (n : Coherent X.R N) : Coherent X.R (obj M N) := by
  refine retract (map (into m) (𝟙 N)) (map (back m) (𝟙 N)) ?_
    (coherent_algebra (Split.proj m) (Split.proper m) (finite_split m) n)
  rw [map_comp,into_back,Category.id_comp,map_id]
end Tensor
end Oka.Grauert.AnalyticSpace
