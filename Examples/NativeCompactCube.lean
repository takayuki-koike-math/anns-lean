module

import ANNS.ChapterI.ManifoldCompactCube
import ANNS.ChapterI.ManifoldCompactPullback

/-! A native cube chart supplies actual compactly supported primitives,
and its top class is provably nonzero. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
open Set Function Bundle TopologicalSpace ANNS
open scoped ContDiff Manifold

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Fin n → ℝ) M] [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M]
    (A : SmoothBundle.AdaptedCenters (E := Fin n → ℝ) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
    (c : OpenPartialHomeomorph M (Fin n → ℝ))
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,Fin n → ℝ) ∞ M) (hs : c.source=univ)
    (ht : ChartScalarReconstruction.targetOpen c=CompactCube.standardDomain n)
    (K : CompactExhaustion M)

example {p : ℕ} (hp : p+1 ≠ n) (η : ManifoldCompactDeRham.Space A K (p+1))
    (hη : ManifoldCompactDeRham.d A K (p+1) η=0) :
    ∃ θ : ManifoldCompactDeRham.Space A K p,ManifoldCompactDeRham.d A K p θ=η :=
  ManifoldCompactCube.primitive_off_top A c hc hs ht K hp η hη

example : ManifoldCompactCube.topClass A c hc hs ht K 1 ≠ 0 :=
  ManifoldCompactCube.topClass_one_ne_zero A c hc hs ht K

example (z : ManifoldCompactDeRham.Cohomology A K n) :
    ManifoldCompactCube.topClass A c hc hs ht K (ManifoldCompactCube.topEquiv A c hc hs ht K z)=z :=
  LinearEquiv.symm_apply_apply _ z
