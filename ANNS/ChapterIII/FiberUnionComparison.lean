module

public import ANNS.ChapterIII.FiberCechInjection
public import ANNS.ChapterIII.BumpDerived

/-! # ANNS III.2.206–209. Degree-one comparison on the union, with restriction to smaller unions -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 320000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FiberExpansion.UnionOne

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
open ANNS.ChapterII OrderedCech OrderedCech.Comparison
open Set Function
attribute [local instance] OrderedCech.has_ext
open ANNS.ChapterIII.Bumping
open OrderedCech.Comparison.Along
open OrderedCech.Comparison.Trace
open OrderedCech.Comparison.FrechetCech
variable {X : TopCat.{0}} {I J : Type} {U : I → Opens X} {V : J → Opens X}
variable {W Z : Opens X} (F : AbSheaf X)

variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]

def traceResult (U : I → Opens X) :
    Hc F U 1 →+ Hs (Trace.inv (iSup U : Opens X) F) 1 where
  toFun z := result U (Set.Subset.refl _) z
  map_zero' := by unfold result;rw [map_zero,map_zero]
  map_add' x y := by unfold result;rw [map_add,map_add]

def iso (W : Opens X) : ambient F W 1 ≃+ Hs (Trace.inv (W : Set X) F) 1 :=
  AddEquiv.ofBijective (theta (X := X) (V := W) (Z := (W : Set X)) (Set.Subset.refl _) F 1)
    (theta_iso W F 1)

def unionMap (U : I → Opens X) : Hc F U 1 →+ ambient F (iSup U) 1 :=
  (iso F (iSup U)).symm.toAddMonoidHom.comp (traceResult F U)

theorem union_theta (z : Hc F U 1) :
    theta (V := iSup U) (Z := (iSup U : Opens X)) (Set.Subset.refl _) F 1 (unionMap F U z) =
      result U (Set.Subset.refl _) z :=
  (iso F (iSup U)).apply_symm_apply (traceResult F U z)

theorem represents (z : Hc F U 1) : Represents z (unionMap F U z) := by
  obtain ⟨x,hx⟩ := represents_exists z
  have e := (theta_iso (iSup U) F 1).1
    ((union_theta F z).trans (hx _ (Set.Subset.refl _)).symm)
  rwa [e]

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] in
theorem trace_inj : Function.Injective (traceResult F U) := by
  intro x y h
  apply (union_bijective F U 1).1
  apply degree_one_inj (Trace.inv (iSup U : Opens X) F)
    ((tr_cover_iff (iSup U : Opens X) U).mpr (Set.Subset.refl _))
  exact h

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] in
theorem trace_surj (h : OnUnion F U) : Function.Surjective (traceResult F U) :=
  (leray_bijective h 1).2.comp (union_bijective F U 1).2

theorem union_injective : Function.Injective (unionMap F U) :=
  (iso F (iSup U)).symm.injective.comp (trace_inj F)

theorem union_surjective (h : OnUnion F U) : Function.Surjective (unionMap F U) :=
  (iso F (iSup U)).symm.surjective.comp (trace_surj F h)

theorem union_refine (r : Refinement U V) (z : Hc F U 1) :
    unionMap F V (onH F.obj r 1 z) = restriction (union_le r) (unionMap F U z) := by
  apply (theta_iso (iSup V) F 1).1
  exact (union_theta F _).trans
    (represents_refine r z _ (represents F z) _ (Set.Subset.refl _)).symm

def atDomain (e : iSup U = W) : Hc F U 1 →+ ambient F W 1 :=
  ((restrictCoh F e.ge 1).hom).comp (unionMap F U)

theorem at_union (z : Hc F U 1) : atDomain F (U := U) rfl z = unionMap F U z := by
  change restrictCoh F (le_refl (iSup U)) 1 (unionMap F U z) = _
  unfold restrictCoh
  rw [show (homOfLE (le_refl (iSup U))).op = 𝟙 _ from rfl,CategoryTheory.Functor.map_id]
  rfl

theorem injective (e : iSup U = W) : Injective (atDomain F e) := by
  subst W
  exact fun _ _ h => union_injective F ((at_union F _).symm.trans (h.trans (at_union F _)))

theorem surjective (e : iSup U = W) (h : OnUnion F U) : Surjective (atDomain F e) := by
  subst W
  intro y
  obtain ⟨x,rfl⟩ := union_surjective F h y
  exact ⟨x,at_union F x⟩

theorem restrict (r : Refinement U V) (e : iSup U = W) (f : iSup V = Z) (i : Z ≤ W)
    (z : Hc F U 1) : restriction i (atDomain F e z) = atDomain F f (onH F.obj r 1 z) := by
  subst W Z
  rw [at_union,at_union,union_refine]

end ANNS.ChapterIII.FiberExpansion.UnionOne



