module

public import ANNS.ChapterII.CompactFrechetComparison
public import ANNS.ChapterII.CompactTraceLocal
public import ANNS.ChapterII.CompactTraceCochain

/-! # II.3.118. The Čech complex on the open union

On the members and intersections of a family, the inverse image to its union
recovers the original sections. Thus the Leray hypothesis on this open subspace
computes its sheaf cohomology using the original topological cochains.
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.Comparison.FrechetCech

universe u

variable {X : TopCat.{u}} {ι κ : Type u} {n : ℕ}
open ANNS.NonnegativeCohomology


open Trace

variable {Z : Set X} {D : Opens X} (F : AbSheaf X)

theorem injective_onSec (hD : (D : Set X) ⊆ Z) : Function.Injective (onSec Z F D) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro s hs
  obtain ⟨A,hA,h,e⟩ := zero_near_trace s hs
  have he : A = D := le_antisymm h (fun x hx ↦ hA (x := ⟨x,hD hx⟩) hx)
  subst A
  exact (res_id F.obj s).symm.trans e

theorem bijective_onSec (hD : (D : Set X) ⊆ Z) : Function.Bijective (onSec Z F D) := by
  refine ⟨injective_onSec F hD,?_⟩
  intro s
  have hi (x : D) : ∃ R : Opens X, x.val ∈ R ∧ R ≤ D ∧ CanLift Z F s R := by
    obtain ⟨U,hx,h,t,e⟩ := local_lift s ⟨x.val,hD x.property⟩ x.property
    refine ⟨U ⊓ D,⟨hx,x.property⟩,inf_le_right,tr_mono Z inf_le_right,
      res F.obj inf_le_left t,?_⟩
    rw [onSec_res,e,res_res]
  choose U hx hu hu' a ha using hi
  have hcover : D ≤ iSup U := fun x h ↦ Opens.mem_iSup.mpr ⟨⟨x,h⟩,hx ⟨x,h⟩⟩
  have hcover' : tr Z D ≤ iSup (tr Z ∘ U) := by
    intro z hz
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (hcover (show z.val ∈ D from hz))
    exact Opens.mem_iSup.mpr ⟨i,hi⟩
  have comp : TopCat.Presheaf.IsCompatible F.obj U a := by
    intro i j
    change res F.obj inf_le_left (a i) = res F.obj inf_le_right (a j)
    apply injective_onSec F (D := U i ⊓ U j) (Z := Z) (fun _ h ↦ hD (hu i h.1))
    rw [onSec_res,onSec_res,ha,ha,res_res,res_res]
  obtain ⟨b,hb,_⟩ := TopCat.Sheaf.existsUnique_gluing' F U D
    (fun i ↦ homOfLE (hu i)) hcover a comp
  refine ⟨b,?_⟩
  apply TopCat.Sheaf.eq_of_locally_eq' (Trace.inv Z F) (tr Z ∘ U) (tr Z D)
    (fun i ↦ homOfLE (tr_mono Z (hu i))) hcover'
  intro i
  exact (onSec_res Z F (hu i) b).symm.trans
    ((congrArg (onSec Z F (U i)) (show res F.obj (hu i) b = a i from hb i)).trans (ha i))

variable (U : ι → Opens X)

theorem restrictUnion_iso : IsIso (restrictComplex (iSup U : Opens X) F U) := by
  let Y := (↑(iSup U : Opens X) : Set X)
  have h (m : ℕ) (t : Fin (m+1) → ι) : (meet U t : Set X) ⊆ Y :=
    fun _ hx ↦ Opens.mem_iSup.mpr ⟨t 0,hx 0⟩
  have hC : ∀ m, IsIso ((restrictComplex Y F U).f m) := by
    intro m
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    constructor
    · intro a b he
      funext t
      exact (bijective_onSec F (h m t)).1 (congrFun he t)
    · intro a
      choose b hb using fun t ↦ (bijective_onSec F (h m t)).2 (a t)
      exact ⟨b,funext hb⟩
  exact HomologicalComplex.Hom.isIso_of_components (restrictComplex Y F U)

theorem union_bijective (n : ℕ) :
    Function.Bijective (onCoh (iSup U : Opens X) F U n) := by
  have := restrictUnion_iso F U
  exact (ConcreteCategory.isIso_iff_bijective _).mp inferInstance

def unionEquiv [SectionSpaces F] (hl : Along.OnUnion F U) (n : ℕ) :
    Q F U n ≃+ Hs (Trace.inv (iSup U : Opens X) F) n :=
  (cechEquiv F U n).trans ((AddEquiv.ofBijective
    (onCoh (iSup U : Opens X) F U n).hom.toAddMonoidHom
    (union_bijective F U n)).trans (AddEquiv.ofBijective _ (leray_bijective hl n)))


end ANNS.ChapterII.OrderedCech.Comparison.FrechetCech
