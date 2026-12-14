module

public import ANNS.ChapterI.IntegralLinearOpenPresheafEquiv

/-! # Products and the zero presheaf preserve exact augmented Cech rows -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
open CategoryTheory Set Function TopologicalSpace

namespace ANNS.Integral.LinearOpenPresheaf
open NativeCechForms
universe u v v' w
variable {M : Type u} [TopologicalSpace M]

def zero : LinearOpenPresheaf.{u,v} M where
  obj _ := AddCommGrpCat.of PUnit.{v+1}
  restriction _ _ _ := 0
  restriction_refl _ _ := Subsingleton.elim _ _
  restriction_comp _ _ _ _ _ _ := Subsingleton.elim _ _

instance zeroSubsingleton (W : Opens M) : Subsingleton ((zero : LinearOpenPresheaf.{u,v} M).obj W) :=
  inferInstanceAs (Subsingleton PUnit)

variable (P : LinearOpenPresheaf.{u,v} M) (Q : LinearOpenPresheaf.{u,v'} M)

def prod : LinearOpenPresheaf.{u,max v v'} M where
  obj W := AddCommGrpCat.of (P.obj W × Q.obj W)
  restriction V W h := (P.restriction V W h).prodMap (Q.restriction V W h)
  restriction_refl W x := Prod.ext (P.restriction_refl W x.1) (Q.restriction_refl W x.2)
  restriction_comp V W Z h h' x :=
    Prod.ext (P.restriction_comp V W Z h h' x.1) (Q.restriction_comp V W Z h h' x.2)

def fst : Hom (prod P Q) P where
  component W := LinearMap.fst ℤ (P.obj W) (Q.obj W)
  natural _ _ _ _ := rfl

def snd : Hom (prod P Q) Q where
  component W := LinearMap.snd ℤ (P.obj W) (Q.obj W)
  natural _ _ _ _ := rfl

variable {ι : Type w} (U : ι → Opens M)

theorem prod_coboundary_fst (q : ℕ) (c : (prod P Q).Cochain U q) :
    (fun t ↦ ((prod P Q).coboundary U q c t).1)=P.coboundary U q (fun t ↦ (c t).1) :=
  (fst P Q).cochainMap_coboundary U q c

theorem prod_coboundary_snd (q : ℕ) (c : (prod P Q).Cochain U q) :
    (fun t ↦ ((prod P Q).coboundary U q c t).2)=Q.coboundary U q (fun t ↦ (c t).2) :=
  (snd P Q).cochainMap_coboundary U q c

theorem prod_rowsExact (hP : P.RowsExact U) (hQ : Q.RowsExact U) :
    (prod P Q).RowsExact U := by
  intro q c hc
  have hp : P.coboundary U (q+1) (fun t ↦ (c t).1)=0 := by
    rw [← prod_coboundary_fst,hc]
    rfl
  have hq : Q.coboundary U (q+1) (fun t ↦ (c t).2)=0 := by
    rw [← prod_coboundary_snd,hc]
    rfl
  obtain ⟨a,ha⟩ := hP q _ hp
  obtain ⟨b,hb⟩ := hQ q _ hq
  refine ⟨fun t ↦ (a t,b t),?_⟩
  have h1 := (prod_coboundary_fst P Q U q (fun t ↦ (a t,b t))).trans ha
  have h2 := (prod_coboundary_snd P Q U q (fun t ↦ (a t,b t))).trans hb
  funext t
  exact Prod.ext (congrFun h1 t) (congrFun h2 t)

theorem prod_augmentationExact (hP : P.AugmentationExact U) (hQ : Q.AugmentationExact U) :
    (prod P Q).AugmentationExact U := by
  constructor
  · intro a b hab
    apply Prod.ext
    · exact hP.1 (congrArg (fun c ↦ fun t ↦ (c t).1) hab)
    · exact hQ.1 (congrArg (fun c ↦ fun t ↦ (c t).2) hab)
  · ext c
    constructor
    · rintro ⟨a,rfl⟩
      exact (prod P Q).augmentation_closed U a
    · intro hc
      have hp : P.coboundary U 0 (fun t ↦ (c t).1)=0 := by
        rw [← prod_coboundary_fst,show (prod P Q).coboundary U 0 c=0 from hc]
        rfl
      have hq : Q.coboundary U 0 (fun t ↦ (c t).2)=0 := by
        rw [← prod_coboundary_snd,show (prod P Q).coboundary U 0 c=0 from hc]
        rfl
      obtain ⟨a,ha⟩ := (show (fun t ↦ (c t).1) ∈ (P.augmentation U).range from hP.2.symm ▸ hp)
      obtain ⟨b,hb⟩ := (show (fun t ↦ (c t).2) ∈ (Q.augmentation U).range from hQ.2.symm ▸ hq)
      refine ⟨(a,b),?_⟩
      funext t
      exact Prod.ext (congrFun ha t) (congrFun hb t)

end ANNS.Integral.LinearOpenPresheaf
