module

public import Oka.MatrixCutTensor

/-! The comparison cone in two consecutive degrees. Solving the comparison problem is exactness. -/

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

def Block.cone (F : Block C j I J) :
    (C.X (j-1) × (I → R)) →ₗ[R] (C.X j × (J → R)) where
  toFun z := (F.lift z.2 - C.left j z.1,F.out z.2)
  map_add' x y := by
    simp only [Prod.snd_add,Prod.fst_add,map_add,Prod.mk_add_mk]
    congr 1
    abel
  map_smul' a x := by
    simp only [Prod.smul_snd,Prod.smul_fst,map_smul,smul_sub,RingHom.id_apply,Prod.smul_mk]

theorem cone_apply (x : C.X j) (a : J → R) :
    G.cone (x,a) = (G.lift a - C.d j x,G.out a) := rfl

theorem Step.exact (s : Step ⊥ F G) : Function.Exact F.cone G.cone := by
  rintro ⟨x,a⟩
  rw [cone_apply,Prod.mk_eq_zero,sub_eq_zero]
  constructor
  · rintro ⟨hx,ha⟩
    obtain ⟨c,y,e,t⟩ := s.solve x a hx.symm (Inside.bottom.mpr ha)
    refine ⟨(-y,c),?_⟩
    exact Prod.ext (show F.lift c - C.left j (-y) = x by
      rw [map_neg,sub_neg_eq_add,add_comm,e]) (sub_eq_zero.mp (Inside.bottom.mp t)).symm
  · rintro ⟨⟨y,c⟩,h⟩
    change (F.lift c - C.left j y,F.out c) = (x,a) at h
    cases h
    rw [map_sub,C.zero,sub_zero,s.chain,s.square]
    exact ⟨rfl,rfl⟩
end Oka.Grauert.Perfect
