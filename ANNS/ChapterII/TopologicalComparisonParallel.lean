module

public import ANNS.ChapterII.CechLifting
public import ANNS.ChapterI.NativeCechAllDegrees

/-! # ANNS II.3.83. The actual sheaf of parallel sections of a flat bundle -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

open CategoryTheory TopologicalSpace Opposite
open scoped ContDiff Manifold

namespace ANNS.ChapterII.OrderedCech.Parallel
open BundleConnection.Primal NativeCechForms NativeCechFlat

variable {E J B : Type} {M : TopCat.{0}} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [Group B] [TopologicalSpace B] {r : ℕ}
    [DistribMulAction B (Fin r → ℂ)] [SMulCommClass B ℂ (Fin r → ℂ)]
    [ContinuousSMul B (Fin r → ℂ)] (c : CousinData.Cocycle J M B) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    {ι : Type} (U : ι → Opens M)

abbrev sectionGroup (W : Opens M) := (Open.d A (c.nativePrimalConnection hc A) W 0).ker

def restriction {V W : Opens M} (i : V ≤ W) :
    sectionGroup c hc A W →+ sectionGroup c hc A V where
  toFun a := ⟨Open.restriction A V W i a.val,by
    change Open.d A _ V 0 (Open.restriction A V W i a.val) = 0
    rw [← Open.restriction_d,a.property,map_zero]⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

def presheaf : M.Presheaf AddCommGrpCat.{0} where
  obj W := AddCommGrpCat.of (sectionGroup c hc A W.unop)
  map i := AddCommGrpCat.ofHom (restriction c hc A (leOfHom i.unop))
  map_id W := by
    apply ConcreteCategory.hom_ext
    intro a
    exact Subtype.ext (Open.restriction_refl A W.unop a.val)
  map_comp i j := by
    apply ConcreteCategory.hom_ext
    intro a
    exact Subtype.ext (Open.restriction_comp A _ _ _ _ _ a.val).symm

def family (s : ∀ i,sectionGroup c hc A (U i)) : Cochain A U 0 0 :=
  fun t ↦ Open.restriction A (intersection U t) (U (t 0)) (fun _ h ↦ h 0) (s (t 0)).val

theorem agrees (s : ∀ i,sectionGroup c hc A (U i))
    (hs : (presheaf c hc A).IsCompatible U s) (i j : ι) {x : M}
    (hi : x ∈ U i) (hj : x ∈ U j) : (s i).val.val x = (s j).val.val x := by
  have e := congrArg (fun a : sectionGroup c hc A (U i ⊓ U j) ↦ a.val.val x) (hs i j)
  change (Open.restriction A _ _ inf_le_left (s i).val).val x =
    (Open.restriction A _ _ inf_le_right (s j).val).val x at e
  rwa [Open.restriction_apply A (U i ⊓ U j) _ _ _ (show x ∈ U i ⊓ U j from ⟨hi,hj⟩),Open.restriction_apply A (U i ⊓ U j) _ _ _ (show x ∈ U i ⊓ U j from ⟨hi,hj⟩)] at e

theorem closed (s : ∀ i,sectionGroup c hc A (U i)) (hs : (presheaf c hc A).IsCompatible U s) :
    NativeCechForms.coboundary A U 0 0 (family c hc A U s) = 0 := by
  funext t
  apply Open.ext A
  intro x hx
  rw [coboundary_apply_at A U 0 0 _ t hx,Fin.sum_univ_two]
  simp only [family,Fin.val_zero,Fin.val_one,pow_zero,pow_one,one_smul,neg_one_smul]
  rw [Open.restriction_apply A _ _ _ _ (intersection_le U _ t hx),
      Open.restriction_apply A _ _ _ _ (intersection_le U _ t hx)]
  exact (sub_eq_zero.mpr (agrees c hc A U s hs _ _ (hx _) (hx _))).trans (by rfl)

theorem sheafCondition : (presheaf c hc A).IsSheaf := by
  apply (definition_3_50_gluing _).mpr
  intro I V s hs
  let a := family c hc A V s
  have ha := closed c hc A V s hs
  let b := gluedForm A V 0 a ha
  have hb : NativeCechForms.augmentation A V 0 b = a := augmentation_gluedForm A V 0 a ha
  have hz : Open.d A (c.nativePrimalConnection hc A) (ambient V) 0 b = 0 := by
    apply NativeCechForms.augmentation_injective A V 1
    rw [← augmentation_d,hb,map_zero]
    funext t
    exact (restriction c hc A (V := intersection V t) (W := V (t 0))
      (fun _ h ↦ h 0) (s (t 0))).property
  refine ⟨show sectionGroup c hc A (ambient V) from ⟨b,hz⟩,?_,?_⟩
  · intro i
    apply Subtype.ext
    apply Open.ext A
    intro x hx
    have e := congrArg (fun w : Cochain A V 0 0 ↦ (w (fun _ ↦ i)).val x) hb
    have ht : x ∈ intersection V (fun _ : Fin 1 ↦ i) := fun _ ↦ hx
    rw [NativeCechForms.augmentation_apply A V 0 b _ ht] at e
    unfold a family at e
    rw [Open.restriction_apply A _ _ _ _ ht] at e
    exact (Open.restriction_apply A _ _ (le_iSup V i) b hx).trans e
  · intro z hz'
    apply Subtype.ext
    apply Open.ext A
    intro x hx
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hx
    have e := congrArg (fun w : sectionGroup c hc A (V i) ↦ w.val.val x) (hz' i)
    have f := congrArg (fun w : Cochain A V 0 0 ↦ (w (fun _ ↦ i)).val x) hb
    have ht : x ∈ intersection V (fun _ : Fin 1 ↦ i) := fun _ ↦ hi
    rw [NativeCechForms.augmentation_apply A V 0 b _ ht] at f
    unfold a family at f
    rw [Open.restriction_apply A _ _ _ _ ht] at f
    exact (Open.restriction_apply A _ _ (le_iSup V i) z.val hi).symm.trans (e.trans f.symm)

def sheaf : AbSheaf M := ⟨presheaf c hc A,sheafCondition c hc A⟩

end ANNS.ChapterII.OrderedCech.Parallel
