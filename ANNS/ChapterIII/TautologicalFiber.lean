module

public import ANNS.ChapterIII.ProjectiveManifold
public import ANNS.ChapterIII.CoordinateBundle

/-! # ANNS III.2.14. A projective point as an actual line and its normalized generator. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

open ANNS.Projective Atlas ProjectiveAtlas HolBundle Bundle
open scoped LinearAlgebra.Projectivization Bundle

namespace Tautological

variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] {p : ℙ ℂ E}

abbrev Fiber (p : ℙ ℂ E) := ↥p.submodule

theorem mem_line (v : E) (hv : v ≠ 0) :
    v ∈ (Projectivization.mk ℂ v hv).submodule := by
  rw [Projectivization.submodule_mk]
  exact Submodule.mem_span_singleton_self _

theorem line_eq {v : E} (hv : v ≠ 0) (h : v ∈ p.submodule) :
    Projectivization.mk ℂ v hv = p := by
  induction p using Projectivization.ind with
  | h w hw =>
    rw [Projectivization.submodule_mk,Submodule.mem_span_singleton] at h
    obtain ⟨t,ht⟩ := h
    exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨t,ht⟩

def generator (e : Frame E n) (p : ℙ ℂ E) : Fiber p :=
  ⟨normalized (lead e) p,by
    induction p using Projectivization.ind with
    | h v hv =>
      rw [Projectivization.submodule_mk,normalized_mk]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)⟩

theorem generator_eq (e : Frame E n) (z : H n) :
    (generator e (point e z)).val = vector e z := by
  change normalized (lead e) (Projectivization.mk ℂ (vector e z) _) = _
  rw [normalized_mk,lead_vector,inv_one,one_smul]

theorem generator_ne (e : Frame E n) (hp : p ∈ chartDomain (lead e)) :
    generator e p ≠ 0 :=
  fun h ↦ normalized_ne_zero _ _ hp (congrArg Subtype.val h)

theorem expand (e : Frame E n) (hp : p ∈ chartDomain (lead e)) (v : Fiber p) :
    lead e v.val • generator e p = v := by
  rcases v with ⟨w,hv⟩
  rw [← congrArg Projectivization.submodule (mk_normalized _ _ hp),
    Projectivization.submodule_mk,Submodule.mem_span_singleton] at hv
  obtain ⟨t,ht⟩ := hv
  apply Subtype.ext
  change lead e w • normalized (lead e) p = w
  rw [← ht,map_smul,normalized_coordinate _ _ hp,smul_eq_mul,mul_one]

theorem good_normalized (b : E ≃L[ℂ] H (n+1)) (e : Frame E m)
    (hp : p ∈ chartDomain (lead e)) :
    (atlas b).Good (normalized (lead e)) p := by
  apply (good_iff (admissible b e) hp).mpr
  change AnalyticAt ℂ (normalized (lead e) ∘ point e) (ratios e p)
  rw [show normalized (lead e) ∘ point e = vector e from funext (generator_eq e)]
  exact vector_analytic _ _

end Tautological

end ANNS.ChapterIII.ComplexGeometry
