module

public import ANNS.ChapterIII.ClosedComplexSpace

/-! # ANNS III.2.37. The ideal sheaf cut out by prescribed stalk conditions -/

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

namespace AnalyticGeometry

open QuotientCoherence

variable {A B : Set R.space} {D : Opens (H n)}

def conditions (P : ∀ p : R.space, Ideal (LocalRing R p)) : DefiningIdeal R where
  sub := {
    obj D := {
      carrier := {s | ∀ (p : R.space) (hp : p ∈ D.unop), germAt R hp s ∈ P p}
      zero_mem' := fun p hp ↦ (map_zero (germAt R hp)).symm ▸ (P p).zero_mem
      add_mem' := by
        intro s t hs ht p hp
        change germAt R hp (s + t) ∈ P p
        rw [map_add]
        exact (P p).add_mem (hs p hp) (ht p hp)
      smul_mem' := by
        intro a s hs p hp
        change germAt R hp ((show Sections R.space D.unop from a) * (show Sections R.space D.unop from s)) ∈ P p
        rw [map_mul]
        exact Ideal.mul_mem_left _ _ (hs p hp) }
    map := by
      intro V W j s hs p hp
      change germAt R hp (R.space.presheaf.map j s) ∈ P p
      exact (germAt_res (R := R) j.unop.le hp s).symm ▸ hs p (j.unop.le hp)
    isSheaf := by
      intro D s hs p hp
      obtain ⟨W,i,h,hw⟩ := hs p hp
      rw [← germAt_res (R := R) i.le hw s]
      exact h p hw }

theorem condition_le (P : ∀ p : R.space, Ideal (LocalRing R p)) (p : R.space) :
    (conditions P).atPoint p ≤ P p := by
  intro z hz
  obtain ⟨U,hp,s,hs,rfl⟩ := ((conditions P).mem_atPoint _).mp hz
  exact hs p hp

def radical (J : DefiningIdeal R) : DefiningIdeal R :=
  conditions (fun p ↦ (J.atPoint p).radical)

theorem radical_stalk (J : DefiningIdeal R) (p : R.space) :
    (radical J).atPoint p = (J.atPoint p).radical := by
  refine le_antisymm (condition_le _ _) ?_
  rintro z ⟨n,hn⟩
  obtain ⟨U,hp,s,rfl⟩ := R.space.presheaf.exists_germ_eq z
  have hs : germAt R hp (s ^ n) ∈ J.atPoint p := by rw [map_pow]; exact hn
  obtain ⟨V,i,hv,h⟩ := (J.germ_mem_iff hp _).mp hs
  refine ((radical J).mem_atPoint _).mpr ⟨V,hv,_,?_,
    R.space.presheaf.germ_res_apply i p hv s⟩
  intro y hy
  refine ⟨n,?_⟩
  rw [← map_pow,← map_pow (R.space.presheaf.map i.op).hom]
  exact J.germ_mem hy h

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
