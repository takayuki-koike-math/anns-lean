module

public import ANNS.ChapterIII.CollarBox

/-! # ANNS III.2.158. Product parametrization and the exact height identity -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1480000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Bumping.Collar

open Set Filter Metric ComplexTangent Plurisubharmonic
open scoped Topology ContDiff
open Oka.Stein Oka.Grauert
open ANNS.ChapterIII.Bumping.Support
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Functions X} {K : Set X} {U W : Opens X} {v : X → ℝ}
    {p : X} {a : Coordinate A}
variable {f g : X × ℝ → X × ℝ} {z : X × ℝ}
variable {S : Set (X × ℝ)} {e h : OpenPartialHomeomorph (X × ℝ) (X × ℝ)}
variable {P : X × ℝ → X}
variable {D : Opens X} {r : ℝ}
variable (b : Box A v K e D r)

namespace Box
include b

theorem around : K ⊆ band e D r := by
  intro x hx
  have a := b.forward (x := (x,0)) ⟨hx,neg_lt_zero.mpr b.pos,b.pos⟩
  rwa [b.swap.fixed (x,0) ⟨hx,rfl⟩] at a

theorem restricts [T2Space X] (k : IsCompact K) :
    IsCompact (closure (band e D r : Set X)) ∧ closure (band e D r : Set X) ⊆ D := by
  have c : IsCompact (strip K r) := k.prod isCompact_Icc
  let f (z : X × ℝ) := (e z).1
  have g : IsCompact (f '' strip K r) :=
    c.image_of_continuousOn (e.continuousOn.fst.mono b.source)
  have s : (band e D r : Set X) ⊆ f '' strip K r := by
    intro x hx
    have i := b.backward hx
    exact ⟨e.symm (x,0),⟨i.1,Ioo_subset_Icc_self i.2⟩,congrArg Prod.fst (e.right_inv hx.1)⟩
  refine ⟨g.closure_of_subset s,(closure_minimal s g.isClosed).trans ?_⟩
  rintro _ ⟨z,hz,rfl⟩
  exact b.inside z hz

def param : (↥K × ↥(Ioo (-r) r)) ≃ₜ ↥(band e D r) where
  toFun q := ⟨(e (q.1.val,q.2.val)).1,b.forward (x := (q.1.val,q.2.val))
    ⟨q.1.property,q.2.property⟩⟩
  invFun y := (⟨(e.symm (y.val,0)).1,(b.backward y.property).1⟩,
    ⟨(e.symm (y.val,0)).2,(b.backward y.property).2⟩)
  left_inv := by
    rintro ⟨⟨x,hx⟩,⟨t,ht⟩⟩
    have m : (x,t) ∈ strip K r := ⟨hx,Ioo_subset_Icc_self ht⟩
    have q : e.symm ((e (x,t)).1,0) = (x,t) := by
      rw [show ((e (x,t)).1,(0:ℝ)) = e (x,t) from Prod.ext rfl (b.height m).symm,
        e.left_inv (b.source m)]
    exact Prod.ext (Subtype.ext (congrArg Prod.fst q)) (Subtype.ext (congrArg Prod.snd q))
  right_inv := by
    intro y
    exact Subtype.ext (congrArg Prod.fst (e.right_inv y.property.1))
  continuous_toFun := by
    have w : Continuous (fun q : ↥K × ↥(Ioo (-r) r) => (q.1.val,q.2.val)) :=
      (continuous_subtypeVal.comp continuous_fst).prodMk (continuous_subtypeVal.comp continuous_snd)
    exact ((e.continuousOn.comp_continuous w (fun q => b.source
      ⟨q.1.property,Ioo_subset_Icc_self q.2.property⟩)).fst).subtype_mk _
  continuous_invFun := by
    have w : Continuous (fun y : band e D r => (y.val,(0:ℝ))) :=
      continuous_subtypeVal.prodMk continuous_const
    have c := e.symm.continuousOn.comp_continuous w (fun y => y.property.1)
    exact (c.fst.subtype_mk _).prodMk (c.snd.subtype_mk _)

theorem param_zero (x : K) :
    (b.param (x,⟨0,neg_lt_zero.mpr b.pos,b.pos⟩)).val = x.val :=
  congrArg Prod.fst (b.swap.fixed (x.val,0) ⟨x.property,rfl⟩)

theorem param_height (x : K) (t : Ioo (-r) r) :
    v (b.param (x,t)).val = t.val :=
  (b.swap.height (x.val,t.val) (b.source ⟨x.property,Ioo_subset_Icc_self t.property⟩)).2

end Box

end ANNS.ChapterIII.Bumping.Collar

