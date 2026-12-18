module

public import Oka.FlatConeRange

/-! Lifting a pair solving the reduced comparison equation to an actual solution. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable {R : Type} [CommRing R] {I J K L : Type}
variable {C E : Cochains R} {j : ℕ} {P : Ideal R} {t : R}
variable {F : Block C j I J} {G : Block C (j+1) J K} {H : Block C (j+2) K L}
variable {e : Arrow C E}

structure Modulo (P : Ideal R) (e : Arrow C E) : Prop where
  onto : ∀ j, Function.Surjective (e.apply j)
  kernel : ∀ j x, e.apply j x = 0 ↔ x ∈ P • (⊤ : Submodule R (C.X j))

theorem Modulo.kills (a : Modulo P e) (F : Block C j I J) : Kills P (F.push e) := by
  have := F.finite
  exact fun _ hx => (a.kernel _ _).mpr (Inside.maps_into F.lift hx)

theorem Modulo.correct (a : Modulo P e) (h : TermFlat C) (r : Ready ⊥ C (j+1) G)
    {x : E.X j} {v : J → R} (t : E.d j x = (G.push e).lift v) (m : Inside P (G.out v)) :
    ∃ (y : C.X j) (w : J → R), e.apply j y = x ∧ Inside P (v-w) ∧
      C.d j y = G.lift w ∧ Inside ⊥ (G.out w) := by
  obtain ⟨z,rfl⟩ := a.onto j x
  obtain ⟨_,H,_,_⟩ := r.next
  have := H.finite
  have hz : G.cone (z,v) ∈ P • (⊤ : Submodule R (C.X (j+1) × (K → R))) := by
    rw [cone_apply]
    apply join_multiple _ (Inside.maps_into LinearMap.id m)
    rw [← a.kernel,map_sub,e.comm,t,sub_eq_zero]
    rfl
  obtain ⟨⟨u,b⟩,hu,hb⟩ := r.correct h hz
  change C.X j at u
  have he : e.apply j u = 0 :=
    (a.kernel _ _).mpr (map_multiple (LinearMap.fst _ _ _) hu)
  have hp : Inside P b := Inside.of_smul (map_multiple (LinearMap.snd _ _ _) hu)
  have hc : G.cone (z-u,v-b) = 0 := by
    change G.cone ((z,v) - (u,b)) = 0
    rw [map_sub,hb,sub_self]
  rw [cone_apply,Prod.mk_eq_zero,sub_eq_zero] at hc
  exact ⟨z-u,v-b,by rw [map_sub,he,sub_zero],by rwa [sub_sub_cancel],
    hc.1.symm,Inside.bottom.mpr hc.2⟩
end Oka.Grauert.Perfect
