module

public import ANNS.ChapterII.CompactThetaZero
public import ANNS.ChapterII.CompactTraceAcyclic

/-! # ANNS II.3.112. Dimension shift on neighborhoods, with no Leray hypothesis -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII

universe u

open scoped Simplicial
open _root_.AlgebraicTopology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace OrderedCech

variable {X : TopCat.{u}} {ι κ τ : Type u}

namespace Comparison

open HomologicalComplex CategoryTheory.Abelian
attribute [local instance] has_ext
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 150000

namespace Along

variable {F : AbSheaf X} {Z : Set X}

variable {U V : Opens X} {G : AbSheaf X} {n : ℕ}
open Trace

attribute [local instance] left right additive

variable {T : ShortComplex (AbSheaf X)}

theorem onto_succ [Trace.PointSeparated Z] (hZ : IsCompact Z) (s : T.ShortExact) [Injective T.X₂]
    (ih : Onto Z T.X₃ n) : Onto Z T.X₁ (n+1) := by
  intro y
  have ht := s.map_of_exact (inverse Z)
  have hy : Sheaf.H.map ((inverse Z).map T.f) (n+1) y = 0 :=
    (acyclic hZ T.X₂ n).elim _ _
  obtain ⟨b,hb⟩ := Sheaf.H.longSequence_exact₁ ht y hy (n₀ := n) rfl
  obtain ⟨V,h,x,hx⟩ := ih b
  refine ⟨V,h,x.comp s.extClass rfl,?_⟩
  rw [theta_delta,hx]
  exact hb

theorem onto [Trace.PointSeparated Z] (hZ : IsCompact Z) (F : AbSheaf X) (n : ℕ) : Onto Z F n := by
  induction n generalizing F with
  | zero => exact onto_zero hZ F
  | succ n ih => exact onto_succ hZ (seq F) (ih _)

theorem res_delta (i : U ≤ V) (s : T.ShortExact) (x : ambient T.X₃ V n) :
    restriction i (x.comp s.extClass rfl : ambient T.X₁ V (n+1)) =
      (restriction i x).comp s.extClass rfl := by
  unfold restriction
  exact (Ext.comp_assoc _ _ _ (zero_add n) rfl (by omega : 0+n+1=n+1)).symm

theorem res_sub (i : U ≤ V) (x y : ambient F V n) :
    restriction i (x-y) = restriction i x - restriction i y := by
  unfold restriction
  rw [sub_eq_add_neg,Ext.comp_add,Ext.comp_neg,sub_eq_add_neg]

theorem detects_succ [Trace.PointSeparated Z] (hZ : IsCompact Z) (s : T.ShortExact) [Injective T.X₂]
    (ih : Detects Z T.X₃ n) : Detects Z T.X₁ (n+1) := by
  intro V hv x hx
  obtain ⟨a,rfl⟩ := Ext.covariant_sequence_exact₁ (generator V) s x
    (Ext.eq_zero_of_injective _) (n₀ := n) rfl
  rw [theta_delta] at hx
  obtain ⟨y,hy⟩ := connectingS_kernel (s.map_of_exact (inverse Z)) _ hx
  obtain ⟨W,hw,b,rfl⟩ := onto hZ T.X₂ n y
  let D := V ⊓ W
  have hd : Z ⊆ (D : Set X) := Set.subset_inter hv hw
  let p : D ≤ V := inf_le_left
  let q : D ≤ W := inf_le_right
  let z : ambient T.X₃ D n := (restriction q b).comp (Ext.mk₀ T.g) (add_zero n)
  have hz : theta hd T.X₃ n (restriction p a - z) = 0 := by
    unfold z
    rw [map_sub,theta_map,theta_res hd hv,theta_res hd hw,sub_eq_zero]
    exact hy.symm
  obtain ⟨U,hu,i,hi⟩ := ih D hd _ hz
  rw [res_sub,sub_eq_zero] at hi
  refine ⟨U,hu,i.trans p,?_⟩
  have hr (x : ambient T.X₁ V (n+1)) :
      restriction (i.trans p) x = restriction i (restriction p x) := by
    unfold restriction change
    rw [Ext.mk₀_comp_mk₀_assoc,← Functor.map_comp,← Functor.map_comp]
    rfl
  rw [hr,res_delta,res_delta,hi,← res_delta]
  have zero : z.comp s.extClass rfl = (0 : ambient T.X₁ D (n+1)) := by
    unfold z
    rw [Ext.comp_assoc_of_second_deg_zero,s.comp_extClass,Ext.comp_zero]
  rw [zero,restriction,Ext.comp_zero]

theorem detects [Trace.PointSeparated Z] (hZ : IsCompact Z) (F : AbSheaf X) (n : ℕ) : Detects Z F n := by
  induction n generalizing F with
  | zero => exact detects_zero Z F
  | succ n ih => exact detects_succ hZ (seq F) (ih _)

end Along

end Comparison

end OrderedCech

end ANNS.ChapterII
