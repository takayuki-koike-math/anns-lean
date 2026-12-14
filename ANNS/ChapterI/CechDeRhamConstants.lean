module

public import ANNS.ChapterI.CechDeRhamRows
public import ANNS.ChapterI.ConnectedOpenZeroCohomology

/-! # The vertical edge is the literal constant-coefficient Cech space

On connected nonempty intersections, the actual kernel of the exterior
derivative in degree zero is the coefficient space. Empty components are
zero. The resulting equivalence uses precisely the nonempty tuples from
ANNS I.7.24, rather than an unrelated abstract constant complex.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function TopologicalSpace
open scoped ContDiff Topology Classical

namespace ANNS.CechDeRham
open OpenEuclideanForms

variable {E ι F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    (U : ι → Opens E)

abbrev NonemptyTuple (q : ℕ) := {t : Fin (q+1) → ι // ∃ x,∀ i,x ∈ U (t i)}

abbrev ConstantCochain (q : ℕ) := NonemptyTuple U q → F

def tuplePoint {q : ℕ} (t : NonemptyTuple U q) : E := t.property.choose

omit [NormedSpace ℝ E] in
theorem tuplePoint_mem {q : ℕ} (t : NonemptyTuple U q) : tuplePoint U t ∈ intersection U t.val :=
  t.property.choose_spec

def constantFormLM (W : Opens E) : F →ₗ[ℂ] Space (F := F) W 0 where
  toFun := constantForm W
  map_add' a b := by
    apply ext_of_eqOn W
    intro x hx
    simp only [constantForm,pack_apply_mem W _ _ hx,OpenEuclideanForms.add_apply]
    ext v
    rfl
  map_smul' z a := by
    apply ext_of_eqOn W
    intro x hx
    simp only [constantForm,pack_apply_mem W _ _ hx,OpenEuclideanForms.smul_apply,RingHom.id_apply]
    ext v
    rfl

def constantCochain (q : ℕ) : ConstantCochain (F := F) U q →ₗ[ℂ] Cochain (F := F) U 0 q where
  toFun a t := constantForm (intersection U t) (if h : ∃ x,∀ i,x ∈ U (t i) then a ⟨t,h⟩ else 0)
  map_add' a b := by
    funext t
    by_cases h : ∃ x,∀ i,x ∈ U (t i)
    · simp only [dite_eq_left h,Pi.add_apply]
      exact (constantFormLM (F := F) (intersection U t)).map_add _ _
    · simp only [dite_eq_right h,Pi.add_apply]
      have hz : constantForm (intersection U t) (0 : F)=0 := (constantFormLM (F := F) (intersection U t)).map_zero
      simp only [hz,add_zero]
  map_smul' z a := by
    funext t
    by_cases h : ∃ x,∀ i,x ∈ U (t i)
    · simp only [dite_eq_left h,Pi.smul_apply,RingHom.id_apply]
      exact (constantFormLM (F := F) (intersection U t)).map_smul _ _
    · simp only [dite_eq_right h,Pi.smul_apply,RingHom.id_apply]
      rw [show constantForm (intersection U t) (0 : F)=0 from (constantFormLM (F := F) (intersection U t)).map_zero,
        smul_zero]

theorem constantCochain_apply (q : ℕ) (a : ConstantCochain (F := F) U q) (t : NonemptyTuple U q) :
    constantCochain U q a t.val=constantForm (intersection U t.val) (a t) :=
  congrArg (constantForm (intersection U t.val)) (dite_eq_left t.property)

theorem constantCochain_closed (q : ℕ) (a : ConstantCochain (F := F) U q) :
    differential U 0 q (constantCochain U q a)=0 := by
  funext t
  exact d_constantForm (intersection U t) _

local instance (q : ℕ) : AddCommGroup (differential (F := F) U 0 q).ker :=
  (differential (F := F) U 0 q).ker.addCommGroup
local instance (q : ℕ) : Module ℂ (differential (F := F) U 0 q).ker :=
  (differential (F := F) U 0 q).ker.module

def columnZeroEquiv (q : ℕ) (hU : ∀ t : Fin (q+1) → ι,IsPreconnected (intersection U t : Set E)) :
    (differential (F := F) U 0 q).ker ≃ₗ[ℂ] ConstantCochain (F := F) U q where
  toFun c t := c.val t.val (tuplePoint U t) (fun i : Fin 0 ↦ i.elim0)
  invFun a := ⟨constantCochain U q a,constantCochain_closed U q a⟩
  left_inv c := by
    apply Subtype.ext
    funext t
    change constantCochain U q (fun s ↦ c.val s.val (tuplePoint U s) (fun i : Fin 0 ↦ i.elim0)) t=c.val t
    by_cases hn : ∃ x,∀ i,x ∈ U (t i)
    · let s : NonemptyTuple U q := ⟨t,hn⟩
      rw [constantCochain_apply U q _ s]
      exact congrArg Subtype.val ((zeroEquiv (intersection U t) (hU t)
        (tuplePoint U s) (tuplePoint_mem U s)).symm_apply_apply ⟨c.val t,congrFun c.property t⟩)
    · apply ext_of_eqOn (intersection U t)
      intro x hx
      exact (hn ⟨x,hx⟩).elim
  right_inv a := by
    funext t
    change constantCochain U q a t.val (tuplePoint U t) (fun i : Fin 0 ↦ i.elim0)=a t
    rw [constantCochain_apply U q a t,constantForm,pack_apply_mem _ _ _ (tuplePoint_mem U t)]
    rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end ANNS.CechDeRham
