module

public import Oka.AnalyticSpaceTensorExact

/-! Descent through right exact rows after tensoring on the left, with an explicit uniqueness principle. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan ComplexStalk StalkModule


namespace Tensor
variable {W X Y Z : AnalyticSpace} {U V : Opens X}
variable {M N P L M' N' : SheafOfModules.{0} X.R}

def asPairing (v : obj M N ⟶ P) : Pairing M N P where
  app {U} s t := action v U (pair s t)
  add_left := by intros; rw [add_pair,map_add]
  add_right := by intros; rw [pair_add,map_add]
  smul_left := by intros; rw [smul_pair,map_smul]
  smul_right := by intros; rw [pair_smul,map_smul]
  res := by intros; rw [← action_res,pair_res]

theorem desc_asPairing (v : obj M N ⟶ P) : (asPairing v).desc = v := by
  apply Tensor.ext
  intro U s t
  exact (asPairing v).desc_pair s t

theorem map_iso (a : M ⟶ M') (b : N ⟶ N') [IsIso a] [IsIso b] : IsIso (map a b) := by
  refine ⟨map (inv a) (inv b),?_,?_⟩
  · rw [map_comp,IsIso.hom_inv_id,IsIso.hom_inv_id,map_id]
  · rw [map_comp,IsIso.inv_hom_id,IsIso.inv_hom_id,map_id]

def congr (a : M ≅ M') (b : N ≅ N') : obj M N ≅ obj M' N' where
  hom := map a.hom b.hom
  inv := map a.inv b.inv
  hom_inv_id := by rw [map_comp,a.hom_inv_id,b.hom_inv_id,map_id]
  inv_hom_id := by rw [map_comp,a.inv_hom_id,b.inv_hom_id,map_id]

variable {C : ShortComplex (SheafOfModules.{0} X.R)}
variable (h : C.Exact) [Epi C.g] (v : obj M C.X₂ ⟶ P) (z : map (𝟙 M) C.f ≫ v = 0)

def factor : obj M C.X₃ ⟶ P :=
  let _ := row_epi M C
  (row_exact M C h).desc v z

@[reassoc]
theorem factor_eq : map (𝟙 M) C.g ≫ factor h v z = v :=
  let _ := row_epi M C
  (row_exact M C h).g_desc v z

theorem factor_unique (w : obj M C.X₃ ⟶ P) (e : map (𝟙 M) C.g ≫ w = v) :
    w = factor h v z := by
  have := map_epi (𝟙 M) C.g
  rw [← cancel_epi (map (𝟙 M) C.g),factor_eq,e]
end Tensor
end Oka.Grauert.AnalyticSpace
