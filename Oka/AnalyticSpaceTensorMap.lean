module

public import Oka.AnalyticSpaceTensorStalk

/-! Functoriality of tensor sheaves in both arguments. -/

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

variable (f : M ⟶ M') (g : N ⟶ N')

def mapPair : Pairing M N (obj M' N') where
  app {U} s t := pair (action f U s) (action g U t)
  add_left := by intros; rw [map_add,add_pair]
  add_right := by intros; rw [map_add,pair_add]
  smul_left := by intros; rw [map_smul,smul_pair]
  smul_right := by intros; rw [map_smul,pair_smul]
  res := by intros; rw [pair_res,action_res,action_res]

def map : obj M N ⟶ obj M' N' := (mapPair f g).desc

theorem map_pair (s : Sec M U) (t : Sec N U) :
    action (map f g) U (pair s t) = pair (action f U s) (action g U t) :=
  (mapPair f g).desc_pair s t

theorem map_comp (f' : M' ⟶ P) (g' : N' ⟶ L) :
    map f g ≫ map f' g' = map (f ≫ f') (g ≫ g') := by
  apply Tensor.ext
  intro U s t
  rw [← action_comp,map_pair,map_pair,map_pair]
  rfl

theorem map_id (M N : SheafOfModules.{0} X.R) :
    map (𝟙 M) (𝟙 N) = 𝟙 (obj M N) := by
  apply Tensor.ext
  intro U s t
  rw [map_pair]
  rfl

def left (M : SheafOfModules.{0} X.R) : SheafOfModules.{0} X.R ⥤ SheafOfModules.{0} X.R where
  obj N := obj M N
  map g := map (𝟙 M) g
  map_id _ := map_id _ _
  map_comp _ _ := by rw [map_comp,Category.id_comp]

def right (N : SheafOfModules.{0} X.R) : SheafOfModules.{0} X.R ⥤ SheafOfModules.{0} X.R where
  obj M := obj M N
  map f := map f (𝟙 N)
  map_id _ := map_id _ _
  map_comp _ _ := by rw [map_comp,Category.id_comp]

def swapPair (M N : SheafOfModules.{0} X.R) : Pairing M N (obj N M) where
  app s t := pair t s
  add_left s s' t := pair_add t s s'
  add_right s t t' := add_pair t t' s
  smul_left a s t := pair_smul a t s
  smul_right a s t := smul_pair a t s
  res i s t := pair_res i t s

theorem swap_swap (M N : SheafOfModules.{0} X.R) :
    (swapPair M N).desc ≫ (swapPair N M).desc = 𝟙 (obj M N) := by
  apply Tensor.ext
  intro U s t
  rw [← action_comp,Pairing.desc_pair]
  exact (swapPair N M).desc_pair t s

def swap (M N : SheafOfModules.{0} X.R) : obj M N ≅ obj N M :=
  ⟨(swapPair M N).desc,(swapPair N M).desc,swap_swap M N,swap_swap N M⟩

theorem swap_pair (s : Sec M U) (t : Sec N U) :
    action (swap M N).hom U (pair s t) = pair t s := (swapPair M N).desc_pair s t

theorem swap_natural :
    map f g ≫ (swap M' N').hom = (swap M N).hom ≫ map g f := by
  apply Tensor.ext
  intro U s t
  rw [← action_comp,← action_comp,map_pair,swap_pair,swap_pair,map_pair]
end Tensor
end Oka.Grauert.AnalyticSpace
