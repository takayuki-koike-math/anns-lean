module

public import Oka.GrauertTheorem
public import Oka.HolomorphicDirect

/-! The direct image theorem using just complex charts on the manifolds, or local analytic embeddings of the reductions. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]


section
variable {d n : ℕ} [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℂ,Fin d → ℂ) ∞ X]
variable [ChartedSpace (Fin n → ℂ) Y] [IsManifold 𝓘(ℂ,Fin n → ℂ) ∞ Y]
variable {D : Opens X} {T : Opens Y} [SecondCountableTopology D] [SecondCountableTopology T]
variable {u : D → T} {M : SheafOfModules.{0} (structureSheaf (E := Fin d → ℂ) D)}

/-- No support hypothesis, relative dimension bound, or choice of expansion. -/
theorem proper_manifold (hu : ContMDiff 𝓘(ℂ,Fin d → ℂ) 𝓘(ℂ,Fin n → ℂ) ∞ u)
    (hf : IsProperMap u) (hM : Coherent _ M) (q : ℕ) :
    Coherent _ (manifoldImage hu q M) := by
  let _ := ChartedSpace.locallyCompactSpace (Fin d → ℂ) D
  let _ := ChartedSpace.locallyCompactSpace (Fin n → ℂ) T
  exact proper_coherent (manifoldMap hu) (manifold_atlas D) (manifold_atlas T) hf hM q

end

variable [LocallyCompactSpace X] [SecondCountableTopology X]
variable [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable {A : Functions X} {B : Functions Y} {f : TopCat.of X ⟶ TopCat.of Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)} {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {T : Thickening R A} {D : Thickening S B}

/-- It is enough to have ordinary local analytic presentations on both reductions. -/
theorem grauert_local {v : Map A B f} (u : Layers.Lift T D v)
    (a : LocalEmbeddings A) (b : LocalEmbeddings B)
    (hf : IsProperMap f) {M : SheafOfModules.{0} R} (hM : Coherent R M) (q : ℕ) :
    Coherent S (((direct u.σ).rightDerived q).obj M) :=
  grauert u a.atlas b.atlas hf hM q

theorem proper_local (v : Map A B f) (a : LocalEmbeddings A) (b : LocalEmbeddings B)
    (hf : IsProperMap f) {M : SheafOfModules.{0} A.R} (hM : Coherent A.R M) (q : ℕ) :
    Coherent B.R (((direct v.ringMap).rightDerived q).obj M) :=
  proper_coherent v a.atlas b.atlas hf hM q

end Oka.Grauert
