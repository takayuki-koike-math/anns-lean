module

public import ANNS.ChapterII.CompactThetaShift
public import ANNS.ChapterII.CompactFrechetOpen

/-! # II.3.118. The Ext comparison for an open subspace

An open cover of the open subspace extends to an ambient family with
exactly that union. Hence acyclicity of restricted injectives follows
directly from the comparison of the two Čech complexes.
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 210000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.Comparison.Along

universe u
open CategoryTheory.Abelian Trace
attribute [local instance] has_ext left right additive

variable {X : TopCat.{u}} {ι : Type u} {F : AbSheaf X} {n : ℕ}

theorem onCoh_open_bijective (V : Opens X) (U : ι → Opens X) (h : iSup U = V)
    (F : AbSheaf X) (n : ℕ) : Function.Bijective (onCoh V F U n) := by
  subst V
  exact FrechetCech.union_bijective F U n

theorem open_cover_zero [Injective F] (V : Opens X)
    (W : ι → Opens (TopCat.of (V : Set X))) (hw : iSup W = ⊤)
    (y : Hc (Trace.inv V F) W (n+1)) : y = 0 := by
  have hu (i : ι) : W i ≤ tr (V : Set X) V :=
    le_top.trans (top_le_tr (Set.Subset.refl (V : Set X)))
  choose U hU he using fun i ↦ Trace.extend (hu i)
  have e : tr (V : Set X) ∘ U = W := funext he
  subst W
  have hV : iSup U = V := le_antisymm (iSup_le hU) ((tr_cover_iff _ U).mp hw)
  obtain ⟨a,rfl⟩ := (onCoh_open_bijective V U hV F (n+1)).2 y
  rw [injective_zero a,map_zero]

theorem open_acyclic (V : Opens X) [T2Space (TopCat.of (V : Set X))]
    [ParacompactSpace (TopCat.of (V : Set X))] (F : AbSheaf X) [Injective F] (n : ℕ) :
    Subsingleton (Hs (Trace.inv V F) (n+1)) := by
  let I := Trace.inv (V : Set X) F
  apply subsingleton_of_forall_eq 0
  intro y
  obtain ⟨z,rfl⟩ := (global_bijective I (n+1)).2 y
  obtain ⟨D,a,rfl⟩ := global_rep I (n+1) z
  rw [open_cover_zero V D.family D.total a,map_zero,map_zero]

theorem res_bijective_eq {D E : Opens X} (he : D = E) (F : AbSheaf X) :
    Function.Bijective (res F.obj he.le) := by
  subst E
  exact ⟨fun x y h ↦ (res_id F.obj x).symm.trans (h.trans (res_id F.obj y)),
    fun x ↦ ⟨x,res_id F.obj x⟩⟩

theorem restrictOpen_bijective (V : Opens X) (F : AbSheaf X) :
    Function.Bijective (restrictTop (V : Set X) F V (Set.Subset.refl _)) := by
  have he := top_unique (top_le_tr (V := V) (Set.Subset.refl (V : Set X)))
  exact (res_bijective_eq he.symm (Trace.inv V F)).comp
    (FrechetCech.bijective_onSec F (D := V) (Set.Subset.refl (V : Set X)))

theorem theta_zero_bijective (V : Opens X) (F : AbSheaf X) :
    Function.Bijective (theta (V := V) (Z := (V : Set X)) (Set.Subset.refl _) F 0) := by
  let e := Sheaf.H.equiv₀.{u} (Trace.inv V F) (isTerminalTop (α := Opens (TopCat.of (V : Set X))))
  constructor
  · intro x y h
    obtain ⟨f,rfl⟩ := (Ext.mk₀_bijective _ _).2 x
    obtain ⟨g,rfl⟩ := (Ext.mk₀_bijective _ _).2 y
    rw [theta_mk,theta_mk] at h
    have he := (sectionsEquiv V F).injective
      ((restrictOpen_bijective V F).1 (e.symm.injective h))
    rw [he]
  · intro y
    obtain ⟨t,ht⟩ := (restrictOpen_bijective V F).2 (e y)
    refine ⟨Ext.mk₀ ((sectionsEquiv V F).symm t),?_⟩
    rw [theta_mk,Equiv.apply_symm_apply,ht]
    exact e.symm_apply_apply y

variable {T : ShortComplex (AbSheaf X)}

theorem theta_succ_bijective {Z : Set X} {V : Opens X} (h : Z ⊆ (V : Set X))
    (s : T.ShortExact) [Injective T.X₂] (hc : Subsingleton (Hs (Trace.inv Z T.X₂) (n+1)))
    (ih : ∀ G : AbSheaf X, Function.Bijective (theta h G n)) :
    Function.Bijective (theta h T.X₁ (n+1)) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨a,rfl⟩ := Ext.covariant_sequence_exact₁ (generator V) s x
      (Ext.eq_zero_of_injective _) (n₀ := n) rfl
    rw [theta_delta] at hx
    obtain ⟨y,hy⟩ := connectingS_kernel (s.map_of_exact (inverse Z)) (theta h T.X₃ n a) hx
    obtain ⟨b,rfl⟩ := (ih T.X₂).2 y
    have he : b.comp (Ext.mk₀ T.g) (add_zero n) = a := by
      apply (ih T.X₃).1
      rw [theta_map]
      exact hy
    rw [← he,Ext.comp_assoc_of_second_deg_zero,s.comp_extClass,Ext.comp_zero]
  · intro y
    have ht := s.map_of_exact (inverse Z)
    have hy : Sheaf.H.map ((inverse Z).map T.f) (n+1) y = 0 :=
      hc.elim _ _
    obtain ⟨b,hb⟩ := Sheaf.H.longSequence_exact₁ ht y hy (n₀ := n) rfl
    obtain ⟨x,hx⟩ := (ih T.X₃).2 b
    refine ⟨x.comp s.extClass rfl,?_⟩
    rw [theta_delta,hx]
    exact hb

theorem theta_bijective (V : Opens X) [T2Space (TopCat.of (V : Set X))]
    [ParacompactSpace (TopCat.of (V : Set X))] (F : AbSheaf X) (n : ℕ) :
    Function.Bijective (theta (V := V) (Z := (V : Set X)) (Set.Subset.refl _) F n) := by
  induction n generalizing F with
  | zero => exact theta_zero_bijective V F
  | succ n ih => exact theta_succ_bijective _ (seq F) (open_acyclic V _ n) ih

end ANNS.ChapterII.OrderedCech.Comparison.Along
