module

public import ANNS.ChapterIII.LiftedTuples
public import ANNS.ChapterIII.TupleRange

/-! # ANNS III.2.34. Every map from a closed model to a domain locally extends to the ambient manifold -/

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
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace LocalCoordinates

open Atlas

variable {Ω : Opens (H n)} {Δ : Opens (H m)}

open LocalComparison

variable (J : DefiningIdeal R) (h : Modeled R) (u : J.object ⟶ model Δ)

include h in
theorem extend (p : J.base) :
    ∃ V : Opens R.space, p.val ∈ V ∧ ∃ F : R.restrict V ⟶ model Δ,
      incl J V ≫ u = inside J V ≫ F := by
  let b := fun k ↦ pull u (coord Δ k)
  obtain ⟨U,hp,a,ha⟩ := J.lift_global b p
  let x : U := ⟨p.val,hp⟩
  have e : (fun k ↦ R.value (U := U) x (a k)) = (show Δ from u.val.base p).val :=
    funext fun k ↦ (value_lift J (a k) (b k) (ha k) ⟨p,hp⟩).trans (base_coord u p k).symm
  have hx : (fun k ↦ R.value (U := U) x (a k)) ∈ Δ := by
    rw [e]
    exact (show Δ from u.val.base p).property
  obtain ⟨V,j,hv,w⟩ := shrink a h x hx
  let F := toModel (h.restrict V) (onWindow a j) w
  refine ⟨V,hv,F,morphism_ext _ _ ((J.noetherian h.noetherian).restrict _) ?_⟩
  intro k
  rw [pull_comp,pull_comp,show pull F (coord Δ k) = _ from toModel_pull _ _ _ k]
  exact (along_window J j (a k) (b k) (ha k)).symm

end LocalCoordinates

end ANNS.ChapterIII.ComplexGeometry
