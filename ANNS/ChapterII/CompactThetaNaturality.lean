module

public import ANNS.ChapterII.CompactTheta
public import ANNS.ChapterII.CompactTraceNaturality

/-! # ANNS II.3.112. Naturality for inclusions, coefficients and connecting maps -/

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

theorem theta_mk (h : Z ⊆ (V : Set X)) (f : generator V ⟶ F) :
    theta h F 0 (Ext.mk₀ f) =
    (Sheaf.H.equiv₀.{u} _ (isTerminalTop (α := Opens (TopCat.of Z)))).symm
      (restrictTop Z F V h (sectionsEquiv V F f)) := by
  change (origin h).comp (Ext.mapExactFunctor (inverse Z) (Ext.mk₀ f)) (zero_add _) = _
  rw [Ext.mapExactFunctor_mk₀]
  change Sheaf.H.map (Trace.map Z f) 0 (origin h) = _
  unfold origin
  rw [Sheaf.H.equiv₀_symm_naturality,← restrictTop_natural,
    ← sections_naturality,Category.id_comp]

theorem origin_res (hu : Z ⊆ (U : Set X)) (hv : Z ⊆ (V : Set X)) (i : U ≤ V) :
    (origin hu).comp (Ext.mk₀ ((inverse Z).map (change i))) (add_zero 0) = origin hv := by
  have e := theta_mk hu (change i)
  change (origin hu).comp (Ext.mapExactFunctor (inverse Z) (Ext.mk₀ (change i))) (zero_add _) = _ at e
  rw [Ext.mapExactFunctor_mk₀] at e
  refine e.trans ?_
  have he := restriction_zero_degree i (𝟙 (generator V))
  rw [Category.comp_id] at he
  rw [he,restrictTop_res hu hv]
  rfl

theorem theta_res (hu : Z ⊆ (U : Set X)) (hv : Z ⊆ (V : Set X))
    (i : U ≤ V) (x : ambient F V n) :
    theta hu F n (restriction i x) = theta hv F n x := by
  change (origin hu).comp (Ext.mapExactFunctor (inverse Z) (restriction i x)) (zero_add _) =
    (origin hv).comp (Ext.mapExactFunctor (inverse Z) x) (zero_add _)
  rw [restriction,Ext.mapExactFunctor_comp,Ext.mapExactFunctor_mk₀,
    ← Ext.comp_assoc_of_second_deg_zero,origin_res hu hv]

theorem theta_map (h : Z ⊆ (V : Set X)) (f : F ⟶ G) (x : ambient F V n) :
    theta h G n (x.comp (Ext.mk₀ f) (add_zero n)) =
      Sheaf.H.map (Trace.map Z f) n (theta h F n x) := by
  change (origin h).comp (Ext.mapExactFunctor (inverse Z) (x.comp (Ext.mk₀ f) (add_zero _))) (zero_add _) = _
  rw [Ext.mapExactFunctor_comp,Ext.mapExactFunctor_mk₀,← Ext.comp_assoc_of_third_deg_zero]
  rfl

variable {T : ShortComplex (AbSheaf X)}

theorem theta_delta (h : Z ⊆ (V : Set X)) (s : T.ShortExact)
    (x : ambient T.X₃ V n) :
    theta h T.X₁ (n+1) (x.comp s.extClass rfl) =
      connectingS (s.map_of_exact (inverse Z)) n (theta h T.X₃ n x) := by
  change (origin h).comp (Ext.mapExactFunctor (inverse Z) (x.comp s.extClass rfl)) (zero_add _) = _
  rw [Ext.mapExactFunctor_comp,Ext.mapExactFunctor_extClass,
    ← Ext.comp_assoc _ _ _ (zero_add n) rfl (by omega : 0+n+1=n+1)]
  rfl

end Along

end Comparison

end OrderedCech

end ANNS.ChapterII
