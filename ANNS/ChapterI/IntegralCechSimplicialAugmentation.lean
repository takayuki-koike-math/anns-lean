module

public import ANNS.ChapterI.IntegralCechSimplicialRows

/-! # The zero Cech row is exactly the cochains of the union

Compatible functions on covering subcomplexes glue to the actual union
subcomplex. The augmentation commutes with the simplicial coboundary.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory
open scoped Simplicial BigOperators Classical

namespace ANNS.Integral.CechSimplicial

universe u v w
variable {X : SSet.{u}} {κ : Type v} (U : κ → X.Subcomplex)
    (F : Type w) [AddCommGroup F]

def union : X.Subcomplex := ⨆ i,U i

theorem mem_union_iff {p : ℕ} (s : X _⦋p⦌) :
    s ∈ (union U).obj _ ↔ ∃ i,s ∈ (U i).obj _ := by simp [union]

def unionInclusion {q : ℕ} (t : Fin (q+1) → κ) :
    (intersection U t : SSet) ⟶ (union U : SSet) :=
  SSet.Subcomplex.homOfLE
    ((iInf_le (fun i ↦ U (t i)) 0).trans (le_iSup U (t 0)))

def augmentation (p : ℕ) : SimplicialCochains.Cochain (union U : SSet) F p →ₗ[ℤ]
    Cochain U F p 0 where
  toFun c t := SimplicialCochains.pullback F (unionInclusion U t) p c
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem augmentation_closed (p : ℕ) (c : SimplicialCochains.Cochain (union U : SSet) F p) :
    coboundary U F p 0 (augmentation U F p c)=0 := by
  funext t s
  simp [coboundary_apply,augmentation,SimplicialCochains.pullback,Fin.sum_univ_two,
    unionInclusion,inclusion]

theorem augmentation_differential (p : ℕ)
    (c : SimplicialCochains.Cochain (union U : SSet) F p) :
    augmentation U F (p+1) (SimplicialCochains.differential (union U : SSet) F p c)=
      differential U F p 0 (augmentation U F p c) := by
  funext t
  exact SimplicialCochains.pullback_differential F (unionInclusion U t) p c

theorem augmentation_injective (p : ℕ) : Function.Injective (augmentation U F p) := by
  intro c d h
  funext s
  obtain ⟨i,hi⟩ := (mem_union_iff U s.val).mp s.property
  have ht : s.val ∈ (intersection U (fun _ : Fin 1 ↦ i)).obj _ :=
    (mem_intersection_iff U _ _).mpr (fun _ ↦ hi)
  exact congrArg (fun a : Cochain U F p 0 ↦ a (fun _ ↦ i) ⟨s.val,ht⟩) h

theorem closed_zero_compatibility (p : ℕ) (c : Cochain U F p 0)
    (hc : coboundary U F p 0 c=0) (s : X _⦋p⦌) (i j : κ)
    (hi : s ∈ (U i).obj _) (hj : s ∈ (U j).obj _) :
    value U F c (fun _ : Fin 1 ↦ i) s=value U F c (fun _ : Fin 1 ↦ j) s := by
  let t : Fin 2 → κ := ![i,j]
  have ht : s ∈ (intersection U t).obj _ := by
    apply (mem_intersection_iff U t s).mpr
    intro k
    fin_cases k <;> assumption
  have h := congrArg (fun a : Cochain U F p 1 ↦ value U F a t s) hc
  rw [coboundary_value U F p 0 c t s ht,value_zero,Fin.sum_univ_two] at h
  have h0 : t ∘ (0 : Fin 2).succAbove=(fun _ : Fin 1 ↦ j) := by funext k; fin_cases k; rfl
  have h1 : t ∘ (1 : Fin 2).succAbove=(fun _ : Fin 1 ↦ i) := by funext k; fin_cases k; rfl
  rw [h0,h1] at h
  have h' : value U F c (fun _ : Fin 1 ↦ j) s-value U F c (fun _ : Fin 1 ↦ i) s=0 := by
    simpa only [Fin.val_zero,Fin.val_one,pow_zero,pow_one,one_smul,neg_one_smul,
      sub_eq_add_neg] using h
  exact (sub_eq_zero.mp h').symm

def descend (p : ℕ) (c : Cochain U F p 0) : SimplicialCochains.Cochain (union U : SSet) F p :=
  fun s ↦ value U F c
    (fun _ ↦ coveringIndex U s.val ((mem_union_iff U s.val).mp s.property)) s.val

theorem augmentation_descend (p : ℕ) (c : Cochain U F p 0)
    (hc : coboundary U F p 0 c=0) : augmentation U F p (descend U F p c)=c := by
  funext t s
  let σ := (unionInclusion U t).app _ s
  let h := (mem_union_iff U σ.val).mp σ.property
  have ht : t=(fun _ : Fin 1 ↦ t 0) := by funext k; fin_cases k; rfl
  change value U F c (fun _ ↦ coveringIndex U s.val h) s.val=c t s
  calc
    _ = value U F c (fun _ : Fin 1 ↦ t 0) s.val :=
      closed_zero_compatibility U F p c hc s.val _ _ (coveringIndex_mem U s.val h)
        ((mem_intersection_iff U t s.val).mp s.property 0)
    _ = value U F c t s.val := congrArg (fun r ↦ value U F c r s.val) ht.symm
    _ = c t s := value_of_mem U F c t s.val s.property

def augmentationEquiv (p : ℕ) : SimplicialCochains.Cochain (union U : SSet) F p ≃ₗ[ℤ]
    (coboundary U F p 0).ker :=
  LinearEquiv.ofBijective ((augmentation U F p).codRestrict _ (augmentation_closed U F p))
    ⟨fun _ _ h ↦ augmentation_injective U F p (congrArg Subtype.val h),
      fun c ↦ ⟨descend U F p c.val,Subtype.ext (augmentation_descend U F p c.val c.property)⟩⟩

theorem augmentationEquiv_apply (p : ℕ)
    (c : SimplicialCochains.Cochain (union U : SSet) F p) :
    (augmentationEquiv U F p c).val=augmentation U F p c := rfl

end ANNS.Integral.CechSimplicial
