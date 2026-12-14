module

public import ANNS.ChapterI.DiffeomorphicCubeDeRham

/-! # Automatic auxiliary data for the native cube computation

An actual diffeomorphism to the open standard cube supplies Hausdorffness,
sigma compactness, an adapted scalar bundle cover and a compact exhaustion.
The user need not separately construct these auxiliary data.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Bundle TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.DiffeomorphicCube

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Fin n → ℝ) M] [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M]
    (f : M ≃ₘ^∞⟮𝓘(ℝ,Fin n → ℝ),𝓘(ℝ,Fin n → ℝ)⟯ CompactCube.standardDomain n)

include f

omit [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M] in
theorem hausdorff : T2Space M := f.toHomeomorph.symm.t2Space

omit [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M] in
theorem locallyCompact : LocallyCompactSpace M := by
  let : LocallyCompactSpace (CompactCube.standardDomain n) :=
    (CompactCube.standardDomain n).isOpen.locallyCompactSpace
  exact f.toHomeomorph.isClosedEmbedding.locallyCompactSpace

omit [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M] in
theorem sigmaCompact : SigmaCompactSpace M := by
  let : LocallyCompactSpace (CompactCube.standardDomain n) :=
    (CompactCube.standardDomain n).isOpen.locallyCompactSpace
  exact f.toHomeomorph.isClosedEmbedding.sigmaCompactSpace

def adaptedCenters :
    SmoothBundle.AdaptedCenters (E := Fin n → ℝ) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)) := by
  letI := sigmaCompact f
  exact (SmoothBundle.nonempty_adaptedCenters (E := Fin n → ℝ) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ))).some

def exhaustion : CompactExhaustion M := by
  letI := locallyCompact f
  letI := sigmaCompact f
  exact default

end ANNS.DiffeomorphicCube
