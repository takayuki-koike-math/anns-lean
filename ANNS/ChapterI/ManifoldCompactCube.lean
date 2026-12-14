module

public import ANNS.ChapterI.ChartCompactCohomology
public import ANNS.ChapterI.StandardCubeCohomology

/-! # I.8.47 on genuine manifold forms in a cube chart

The actual compact de Rham quotient is zero away from the dimension and
complex-linearly equivalent to C in top degree. The top functional is the
existing iterated coordinate integral transported through the actual chart
comparison. A global oriented-manifold integral is not presumed here.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Bundle TopologicalSpace
open scoped ContDiff Manifold Distributions

namespace ANNS.ManifoldCompactCube
open ChartScalarReconstruction ManifoldCompactDeRham

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Fin n → ℝ) M] [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M]
    (A : SmoothBundle.AdaptedCenters (E := Fin n → ℝ) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
    (c : OpenPartialHomeomorph M (Fin n → ℝ))
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,Fin n → ℝ) ∞ M) (hs : c.source=univ)
    (ht : targetOpen c=CompactCube.standardDomain n) (K : CompactExhaustion M)

local instance instManifoldCompactCube1 (U : Opens (Fin n → ℝ)) (p : ℕ) : AddCommGroup (CompactDeRham.cycles (F := ℂ) U p) :=
  (CompactDeRham.cycles (F := ℂ) U p).addCommGroup
local instance instManifoldCompactCube2 (U : Opens (Fin n → ℝ)) (p : ℕ) : Module ℂ (CompactDeRham.cycles (F := ℂ) U p) :=
  (CompactDeRham.cycles (F := ℂ) U p).module

def coordinateEquiv (p : ℕ) : Cohomology A K p ≃ₗ[ℂ]
    CompactDeRham.Cohomology (F := ℂ) (CompactCube.standardDomain n) p := by
  have e : Cohomology A K p ≃ₗ[ℂ] CompactDeRham.Cohomology (F := ℂ) (targetOpen c) p :=
    ChartCompactForms.cohomologyEquiv A c hc hs K p
  rw [ht] at e
  exact e

def topEquiv : Cohomology A K n ≃ₗ[ℂ] ℂ :=
  (coordinateEquiv A c hc hs ht K n).trans (CompactCube.standardTopEquiv ℂ n)

include hc hs ht in
theorem off_top_subsingleton (p : ℕ) (hp : p ≠ n) : Subsingleton (Cohomology A K p) := by
  let : Subsingleton (CompactDeRham.Cohomology (F := ℂ) (CompactCube.standardDomain n) p) :=
    CompactCube.standard_off_top ℂ n p hp
  exact ⟨fun a b ↦ (coordinateEquiv A c hc hs ht K p).injective (Subsingleton.elim _ _)⟩

include hc hs ht in
theorem top_nontrivial : Nontrivial (Cohomology A K n) :=
  (topEquiv A c hc hs ht K).surjective.nontrivial

def topClass (z : ℂ) : Cohomology A K n := (topEquiv A c hc hs ht K).symm z

theorem topEquiv_topClass (z : ℂ) : topEquiv A c hc hs ht K (topClass A c hc hs ht K z)=z :=
  LinearEquiv.apply_symm_apply _ z

theorem topClass_one_ne_zero : topClass A c hc hs ht K 1 ≠ 0 := by
  intro h
  have he := congrArg (topEquiv A c hc hs ht K) h
  rw [topEquiv_topClass,map_zero] at he
  exact one_ne_zero he

include hc hs ht in
theorem primitive_off_top {p : ℕ} (hp : p+1 ≠ n)
    (η : Space A K (p+1)) (hη : d A K (p+1) η=0) :
    ∃ θ : Space A K p,d A K p θ=η := by
  let : Subsingleton (Cohomology A K (p+1)) := off_top_subsingleton A c hc hs ht K (p+1) hp
  have he : classOf A K (p+1) ⟨η,hη⟩=classOf A K (p+1) 0 := Subsingleton.elim _ _
  have hb := (classOf_eq_iff A K (p+1) ⟨η,hη⟩ 0).mp he
  rw [sub_zero] at hb
  obtain ⟨θ,hθ⟩ := hb
  exact ⟨θ,congrArg Subtype.val hθ⟩

theorem top_exact_iff (η : cycles A K n) :
    topEquiv A c hc hs ht K (classOf A K n η)=0 ↔ η ∈ boundaries A K n := by
  rw [← (topEquiv A c hc hs ht K).map_zero]
  rw [(topEquiv A c hc hs ht K).injective.eq_iff]
  change classOf A K n η=classOf A K n 0 ↔ _
  rw [classOf_eq_iff,sub_zero]

end ANNS.ManifoldCompactCube
