module

public import ANNS.ChapterII.StalkBasisSections

/-! # ANNS II.3.103–105. Coordinate functionals on the stalk and independence of the germs. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.StalkBasis

open Modules Descent Descent.Frame RankDescent Twist.LocalCoordinates
open MonoidalCategory
open scoped TensorProduct
universe u
variable {X : RingedSpace.{u}} {U V W T D : Opens X} {M N P Q : Modules.Mod X} {x : X}
open TensorStalk
open Twist SheafOfModules
open scoped Classical
variable {I : Type u} (e : M.over U ≅ localFree U I) (hx : x ∈ U)

include hx in
theorem value_exists (i : I) (z : stalk M x) : ∃ w : X.presheaf.stalk x,
    ∀ {T : Opens X} (h : T ≤ U) (ht : x ∈ T) (a : sec M T), germ M ht a = z →
      w = germR ht (readAt e h i a) := by
  obtain ⟨V,k,hv,b,rfl⟩ := rep hx z
  refine ⟨germR hv (readAt e k i b),?_⟩
  intro T h ht a ha
  obtain ⟨D,hd,l,m,he⟩ := equal_after hv ht b a ha.symm
  refine (germR_res l (readAt e k i b) hd).symm.trans
    (Eq.trans ?_ (germR_res m (readAt e h i a) hd))
  rw [← read_res,← read_res,he]

def value (hx : x ∈ U) (i : I) (z : stalk M x) := (value_exists e hx i z).choose

theorem value_germ (h : T ≤ U) (ht : x ∈ T) (i : I) (a : sec M T) :
    value e hx i (germ M ht a) = germR ht (readAt e h i a) :=
  (value_exists e hx i _).choose_spec h ht a rfl

def coordinate (hx : x ∈ U) (i : I) : stalk M x →ₗ[X.presheaf.stalk x] X.presheaf.stalk x where
  toFun := value e hx i
  map_add' z w := by
    obtain ⟨T,k,ht,a,rfl⟩ := rep hx z
    obtain ⟨D,l,hd,b,rfl⟩ := rep ht w
    rw [← germ_res l a hd,← map_add,value_germ e hx (l.trans k),
      value_germ e hx (l.trans k),value_germ e hx (l.trans k),map_add,map_add]
  map_smul' r z := by
    obtain ⟨T,k,ht,a,rfl⟩ := rep hx z
    obtain ⟨D,l,hd,s,rfl⟩ := X.presheaf.exists_le_germ_eq r ht
    change value e hx i (germR hd s • germ M ht a) = germR hd s * value e hx i (germ M ht a)
    rw [← germ_res l a hd,← germ_smul,value_germ e hx (l.trans k),
      value_germ e hx (l.trans k),map_smul,smul_eq_mul,map_mul]

def vector (hx : x ∈ U) (i : I) := germ M hx (generator e le_rfl i)

theorem coordinate_vector (i j : I) :
    coordinate e hx i (vector e hx j) = if j = i then 1 else 0 := by
  change value e hx i (germ M hx _) = _
  rw [value_germ e hx le_rfl,dual]
  split <;> simp

theorem independent : LinearIndependent (X.presheaf.stalk x) (vector e hx) := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  have h := congrArg (coordinate e hx i) hg
  rw [map_sum,map_zero,Finset.sum_eq_single_of_mem i hi,map_smul,coordinate_vector,
    ite_eq_left rfl,smul_eq_mul,mul_one] at h
  · exact h
  · intro j _ hj
    rw [map_smul,coordinate_vector,ite_eq_right hj,smul_zero]

end ANNS.ChapterII.Ringed.StalkBasis
