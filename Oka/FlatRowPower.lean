module

public import Oka.FiniteCoverSequence

/-! Finite powers of a coherent sheaf. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Stein.Thickening SiteSections ComplexStalk StalkRing StalkModule Cartan Cech Parameter Adic RegularSequence
variable {X : Type} [TopologicalSpace X]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {M N L : SheafOfModules.{0} R} {n m : ℕ}

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

abbrev copies (M : SheafOfModules.{0} R) (n : ℕ) := ⨁ (fun _ : Fin n => M)

abbrev putAt (M : SheafOfModules.{0} R) (i : Fin n) : M ⟶ copies M n :=
  biproduct.ι (fun _ : Fin n => M) i

abbrev takeAt (M : SheafOfModules.{0} R) (i : Fin n) : copies M n ⟶ M :=
  biproduct.π (fun _ : Fin n => M) i

def tailIn (M : SheafOfModules.{0} R) (n : ℕ) : copies M n ⟶ copies M (n+1) :=
  biproduct.desc (f := fun _ : Fin n => M) (fun i : Fin n => putAt M i.succ)

def tailOut (M : SheafOfModules.{0} R) (n : ℕ) : copies M (n+1) ⟶ copies M n :=
  biproduct.lift (f := fun _ : Fin n => M) (fun i : Fin n => takeAt M i.succ)

theorem tail_zero (M : SheafOfModules.{0} R) (n : ℕ) : tailIn M n ≫ takeAt M 0 = 0 := by
  apply biproduct.hom_ext'
  intro i
  rw [tailIn,biproduct.ι_desc_assoc,biproduct.ι_π_ne _ i.succ_ne_zero,comp_zero]

theorem tail_id (M : SheafOfModules.{0} R) (n : ℕ) : tailIn M n ≫ tailOut M n = 𝟙 _ := by
  apply biproduct.hom_ext'
  intro i
  apply biproduct.hom_ext
  intro j
  rw [tailIn,biproduct.ι_desc_assoc,tailOut,Category.assoc,biproduct.lift_π,Category.comp_id]
  by_cases h : i = j
  · subst j
    rw [biproduct.ι_π_self,biproduct.ι_π_self]
  · rw [biproduct.ι_π_ne _ (Fin.succ_injective _ |>.ne h),biproduct.ι_π_ne _ h]

theorem tail_total (M : SheafOfModules.{0} R) (n : ℕ) :
    tailOut M n ≫ tailIn M n + takeAt M 0 ≫ putAt M 0 = 𝟙 _ := by
  rw [← biproduct.total (f := fun _ : Fin (n+1) => M),Fin.sum_univ_succ,
    add_comm (tailOut M n ≫ tailIn M n)]
  congr 1
  rw [← Category.comp_id (tailOut M n),← biproduct.total (f := fun _ : Fin n => M),
    Preadditive.comp_sum,Preadditive.sum_comp]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Category.assoc,tailOut,biproduct.lift_π,Category.assoc,tailIn,biproduct.ι_desc]
theorem copies_coherent (h : Coherent R M) (n : ℕ) :
    Coherent R (copies M n) := by
  induction n with
  | zero =>
    apply Layers.zero_from h
    apply (IsZero.iff_id_eq_zero _).mpr
    rw [← biproduct.total (f := fun _ : Fin 0 => M)]
    simp
  | succ n ih =>
    let S := ShortComplex.mk (tailIn M n) (takeAt M 0) (tail_zero M n)
    let s : S.Splitting := ⟨tailOut M n,putAt M 0,tail_id M n,
      biproduct.ι_π_self _ _,tail_total M n⟩
    exact coherent_extension s.shortExact ih h

end Oka.Grauert.Perfect
