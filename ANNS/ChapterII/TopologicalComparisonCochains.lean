module

public import ANNS.ChapterII.CechLifting
public import ANNS.ChapterI.IntegralGoodCoverNaturality
public import Mathlib.Topology.LocallyConstant.Basic

/-! # ANNS II.3.81. From the unrestricted nerve to sections of the constant sheaf

The source has no coordinate at an empty intersection. The target has a unique
section there. No choice of a value of G on an empty intersection is needed.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.TopologicalComparison

open Comparison ANNS.Integral

universe u

variable {X : TopCat.{u}} {ι : Type u} {U : ι → Opens X} {n : ℕ}
    {G F : Type u} [AddCommGroup G] [AddCommGroup F]

/-- The sheaf of locally constant functions, for an arbitrary abelian group. -/
def locallyConstant (X : TopCat.{u}) (G : Type u) [AddCommGroup G] : AddLocal X G where
  pred := fun f ↦ IsLocallyConstant f
  res := fun i _ h ↦ h.comp_continuous (continuous_subtypeVal.subtype_mk _)
  locality := by
    intro U f h
    apply IsLocallyConstant.iff_isOpen_fiber.mpr
    intro y
    apply isOpen_iff_forall_mem_open.mpr
    intro x hx
    obtain ⟨V,hxV,j,hj⟩ := h x
    let s : Set V := (fun z ↦ f (j z)) ⁻¹' {y}
    have hs : IsOpen s := IsLocallyConstant.iff_isOpen_fiber.mp hj y
    refine ⟨Subtype.val ⁻¹' (Subtype.val '' s),?_,
      ((V.isOpen.isOpenMap_subtypeVal) s hs).preimage continuous_subtypeVal,⟨⟨x.val,hxV⟩,hx,rfl⟩⟩
    rintro w ⟨v,hv,e⟩
    have hw : j v = w := Subtype.ext e
    rw [← hw]
    exact hv
  zero_mem := fun _ ↦ IsLocallyConstant.const 0
  add_mem := fun h k ↦ h.add k
  neg_mem := fun h ↦ h.neg

abbrev GX (X : TopCat.{u}) (G : Type u) [AddCommGroup G] : AbSheaf X :=
  (locallyConstant X G).sheaf

def coefficient (X : TopCat.{u}) (f : F →ₗ[ℤ] G) : GX X F ⟶ GX X G :=
  (locallyConstant X F).map (locallyConstant X G) f.toAddMonoidHom
    (fun h ↦ IsLocallyConstant.comp h f)

abbrev sets (U : ι → Opens X) : ι → Set X := fun i ↦ U i

def eval (G : Type u) [AddCommGroup G] {W : Opens X} (x : W) : S (GX X G).obj W →+ G where
  toFun c := c.val x
  map_zero' := rfl
  map_add' _ _ := rfl

def tupleAt (t : Fin (n+1) → ι) (x : meet U t) : CechCochains.Tuple (sets U) n :=
  ⟨t,x.val,x.property⟩

def toSections (U : ι → Opens X) (G : Type u) [AddCommGroup G] (n : ℕ) :
    CechCochains.Cochain (sets U) G n →ₗ[ℤ] A (GX X G) U n where
  toFun c t := ⟨fun x ↦ c (tupleAt t x),by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    exact fun _ ↦ Filter.Eventually.of_forall fun _ ↦ rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem eval_toSections (c : CechCochains.Cochain (sets U) G n) (t : Fin (n+1) → ι)
    (x : meet U t) : eval G x (toSections U G n c t) = c (tupleAt t x) := rfl

theorem toSections_injective (U : ι → Opens X) (G : Type u) [AddCommGroup G] (n : ℕ) :
    Function.Injective (toSections U G n) := by
  intro a b h
  funext t
  obtain ⟨x,hx⟩ := t.2
  exact congrArg (eval G (W := meet U t.1) ⟨x,hx⟩) (congrFun h t.1)

theorem toSections_d (c : CechCochains.Cochain (sets U) G n) :
    toSections U G (n+1) (CechCochains.coboundary (sets U) G n c) =
      d (GX X G) U n (toSections U G n c) := by
  funext t
  apply Subtype.ext
  funext x
  change eval G x (toSections U G (n+1) (CechCochains.coboundary (sets U) G n c) t) =
    eval G x (coboundary (GX X G).obj U n (toSections U G n c) t)
  rw [eval_toSections,CechCochains.coboundary_apply,coboundary_apply,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul]
  rfl

def ConnectedIntersections (U : ι → Opens X) : Prop :=
  ∀ n (t : Fin (n+1) → ι), PreconnectedSpace (meet U t)

def Good (U : ι → Opens X) : Prop :=
  ∀ n (t : Fin (n+1) → ι), (⋂ i, sets U (t i)).Nonempty → ContractibleSpace (⋂ i, sets U (t i))

theorem Good.connected (h : Good U) : ConnectedIntersections U := by
  intro n t
  have he : (meet U t : Set X) = ⋂ i, sets U (t i) := by ext x; simp [meet,sets]
  change PreconnectedSpace (meet U t : Set X)
  rw [he]
  rcases (⋂ i, sets U (t i)).eq_empty_or_nonempty with e | e
  · rw [e]
    infer_instance
  · let := h n t e
    infer_instance

theorem toSections_surjective (h : ConnectedIntersections U) (G : Type u) [AddCommGroup G]
    (n : ℕ) : Function.Surjective (toSections U G n) := by
  intro a
  have pt (t : CechCochains.Tuple (sets U) n) : Nonempty (meet U t.1) := by
    obtain ⟨x,hx⟩ := t.2
    exact ⟨⟨x,hx⟩⟩
  refine ⟨fun t ↦ eval G (Classical.choice (pt t)) (a t.1),?_⟩
  funext t
  apply Subtype.ext
  funext x
  let := h n t
  exact IsLocallyConstant.apply_eq_of_preconnectedSpace (f := (a t).val)
    (a t).property (Classical.choice (pt (tupleAt t x))) x

end ANNS.ChapterII.OrderedCech.TopologicalComparison
