module

public import Oka.GrauertManifold

/-! Projection of a compact family over a noncompact base. Properness follows from compactness of the factor. The fibre may have arbitrary dimension. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf
variable {K Y : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
  [SecondCountableTopology K] [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
  [SecondCountableTopology Y]
variable {A : Functions (K × Y)} {B : Functions Y}


abbrev sndMap (K Y : Type) [TopologicalSpace K] [TopologicalSpace Y] :
    TopCat.of (K × Y) ⟶ TopCat.of Y := TopCat.ofHom ⟨Prod.snd,continuous_snd⟩

omit [T2Space K] [SecondCountableTopology K] [SecondCountableTopology Y] in
theorem proper_snd : IsProperMap (sndMap K Y) := by
  apply isProperMap_iff_isCompact_preimage.mpr
  refine ⟨continuous_snd,fun S hS => ?_⟩
  have e : sndMap K Y ⁻¹' S = (Set.univ : Set K) ×ˢ S := by
    ext p
    exact (and_iff_right (mem_univ p.1)).symm
  rw [e]
  exact isCompact_univ.prod hS

theorem projection_coherent (v : Map A B (sndMap K Y))
    (a : LocalEmbeddings A) (b : LocalEmbeddings B)
    {M : SheafOfModules.{0} A.R} (hM : Coherent A.R M) (q : ℕ) :
    Coherent B.R (((direct v.ringMap).rightDerived q).obj M) :=
  proper_local v a b proper_snd hM q

variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of (K × Y))}
  {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
  {T : Thickening R A} {D : Thickening S B}

theorem projection_thick {v : Map A B (sndMap K Y)} (u : Layers.Lift T D v)
    (a : LocalEmbeddings A) (b : LocalEmbeddings B)
    {M : SheafOfModules.{0} R} (hM : Coherent R M) (q : ℕ) :
    Coherent S (((direct u.σ).rightDerived q).obj M) :=
  grauert_local u a b proper_snd hM q

end Oka.Grauert
