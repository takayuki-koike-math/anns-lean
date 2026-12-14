module

public import ANNS.ChapterI.CellDisk
public import Mathlib.GroupTheory.PresentedGroup

/-! # One-relator complexes with their actual fundamental groups
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open Set Function Topology unitInterval
open scoped Classical

namespace ANNS.AlgebraicTopology.Cell


namespace Rose

open Cylinder Cylinder.Space
variable {E G H : Type*} [TopologicalSpace E] [DiscreteTopology E] [Group G] [Group H]

abbrev Word (E : Type*) := List (E × Bool)

def evalWord (k : E → G) : Word E → G
  | [] => 1
  | (e,b)::l => (if b then (k e)⁻¹ else k e) * evalWord k l

omit [TopologicalSpace E] [DiscreteTopology E] in
theorem map_eval (k : E → G) (φ : G →* H) (l : Word E) :
    φ (evalWord k l) = evalWord (φ ∘ k) l := by
  induction l with
  | nil => exact map_one φ
  | cons a l ih => obtain ⟨a,b⟩ := a; cases b <;> simp [evalWord,ih]

def spell : Word E → Path (root E) (root E)
  | [] => Path.refl _
  | (e,b)::l =>
    let edge := if b then (loop e).symm else loop e
    if l = [] then edge else edge.trans (spell l)

omit [DiscreteTopology E] in
theorem spell_weight {w : (I → Graph E) → G} (hw : FlatOn univ w) (l : Word E) :
    w (spell l) = evalWord (fun i ↦ w (loop i)) l := by
  induction l with
  | nil => exact hw.refl _
  | cons a l ih =>
    obtain ⟨e,b⟩ := a
    by_cases h : l = []
    · subst l; cases b <;> simp [evalWord,spell,hw.symm]
    · cases b <;> simp [evalWord,spell,h,hw.trans,hw.symm,ih]

abbrev Complex (l : Word E) := Filled (spell l)

def point (l : Word E) : Complex l := base (root E)

def generator (l : Word E) (e : E) : Pi1 (Complex l) (point l) :=
  loopClass ((loop e).map continuous_base)

omit [DiscreteTopology E] in
theorem connected (l : Word E) : PathConnectedSpace (Complex l) := by
  let : PathConnectedSpace (Graph E) := joined E
  exact filled_connected _

omit [DiscreteTopology E] in
theorem only_relation (l : Word E) : evalWord (generator l) l = 1 := by
  let : PathConnectedSpace (Complex l) := connected l
  obtain ⟨s,hs⟩ := paths_from (point l)
  let φ := MonoidHom.id (Pi1 (Complex l) (point l))
  let u := readPath s φ
  have hu : FlatOn univ u := flat_readPath s φ
  have h := hu.pull (includeBase (spell l)).continuous.continuousOn
    (S := univ) (fun _ _ ↦ trivial)
  have he : (fun i ↦ u (includeBase (spell l) ∘ loop i)) = generator l := by
    funext i
    exact readPath_loop s hs φ ((loop i).map continuous_base)
  have e := spell_weight h l
  rw [he] at e
  exact e.symm.trans (kills hu)

/-- Every assignment satisfying the specified word relation extends
to the fundamental group of the actual attached space. -/
theorem realise_complex (l : Word E) (k : E → G) (hk : evalWord k l = 1) :
    ∃ φ : Pi1 (Complex l) (point l) →* G,∀ i,φ (generator l i) = k i := by
  obtain ⟨w,hw,he⟩ := realise k
  have hs : w (spell l) = 1 := by rw [spell_weight hw,funext he,hk]
  obtain ⟨u,hu,hh⟩ := extend_disk _ hw hs
  exact ⟨hu.rep (point l),fun i ↦ (hh _ (loop i).continuous).trans (he i)⟩

theorem hom_ext (l : Word E) {φ ψ : Pi1 (Complex l) (point l) →* G}
    (h : ∀ e,φ (generator l e) = ψ (generator l e)) : φ = ψ := by
  let : PathConnectedSpace (Complex l) := connected l
  obtain ⟨s,hs⟩ := paths_from (point l)
  have hu := flat_readPath s φ
  have hv := flat_readPath s ψ
  have hf := (includeBase (spell l)).continuous.continuousOn (s := univ)
  have HH (i : E) : readPath s φ (base ∘ loop i) = readPath s ψ (base ∘ loop i) :=
    (readPath_loop s hs φ ((loop i).map continuous_base)).trans
      ((h i).trans (readPath_loop s hs ψ ((loop i).map continuous_base)).symm)
  obtain ⟨d,hd,hd'⟩ := compare_loops (hu.pull hf (fun _ _ ↦ trivial))
    (hv.pull hf (fun _ _ ↦ trivial)) HH
  obtain ⟨D,hD,e⟩ := compare_disk hu hv hd
  exact Related.hom_eq hs hD ((e (root E)).trans hd')

def rels (l : Word E) : Set (FreeGroup E) := {evalWord FreeGroup.of l}

omit [TopologicalSpace E] [DiscreteTopology E] in
theorem of_rel (l : Word E) :
    evalWord (PresentedGroup.of (rels := rels l)) l = 1 := by
  change evalWord ((PresentedGroup.mk (rels l)) ∘ FreeGroup.of) l = _
  rw [← map_eval]
  exact PresentedGroup.one_of_mem (show evalWord FreeGroup.of l ∈ rels l from rfl)

omit [DiscreteTopology E] in
theorem generators_rel (l : Word E) :
    ∀ r ∈ rels l, FreeGroup.lift (generator l) r = 1 := by
  rintro r (hr : r = _)
  rw [hr,map_eval,show FreeGroup.lift (generator l) ∘ FreeGroup.of = generator l from
    funext fun _ ↦ FreeGroup.lift_apply_of,only_relation]

/-- Seifert–van Kampen for a graph with one vertex and one 2-cell. -/
def presentation (l : Word E) : PresentedGroup (rels l) ≃* Pi1 (Complex l) (point l) :=
  let φ := PresentedGroup.toGroup (generators_rel l)
  let ψ := (realise_complex l _ (of_rel l)).choose
  have hψ : ∀ i,ψ (generator l i) = PresentedGroup.of i :=
    (realise_complex l _ (of_rel l)).choose_spec
  have hl : ψ.comp φ = MonoidHom.id _ := by
    apply PresentedGroup.ext
    intro i
    simp [φ,hψ]
  have hr : φ.comp ψ = MonoidHom.id _ := by
    apply hom_ext l
    intro i
    simp [φ,hψ]
  { toFun := φ
    invFun := ψ
    left_inv := fun a ↦ DFunLike.congr_fun hl a
    right_inv := fun a ↦ DFunLike.congr_fun hr a
    map_mul' := map_mul φ }

@[simp] theorem presentation_of (l : Word E) (i : E) :
    presentation l (PresentedGroup.of i) = generator l i :=
  PresentedGroup.toGroup.of (generators_rel l)


end Rose

end ANNS.AlgebraicTopology.Cell
