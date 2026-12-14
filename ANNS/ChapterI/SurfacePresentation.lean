module

public import ANNS.ChapterI.CellPresentation
public import Mathlib.Data.List.FinRange
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-! # ANNS I.7.7 and §8.4 — the group of the genus-g polygon
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open Set Function Topology unitInterval
open scoped Classical

namespace ANNS.AlgebraicTopology.Cell


namespace Surface

open Rose
variable {g : ℕ} {G X Y : Type*} [Group G] [TopologicalSpace X] [TopologicalSpace Y]

abbrev Handle (g : ℕ) := Fin g × Bool

def block (j : Fin g) : Word (Handle g) :=
  [((j,false),false),((j,true),false),((j,false),true),((j,true),true)]

/-- Read the 4g edges in counterclockwise order, with the two orientations
of each generator. The empty word gives a sphere. -/
def boundary (g : ℕ) : Word (Handle g) := (List.finRange g).flatMap block

def comm (x y : G) := x * y * x⁻¹ * y⁻¹

theorem word_blocks (k : Handle g → G) (js : List (Fin g)) :
    evalWord k (js.flatMap block) =
    (js.map fun j ↦ comm (k (j,false)) (k (j,true))).prod := by
  induction js with
  | nil => rfl
  | cons j js ih => simp [block,evalWord,comm,mul_assoc,ih]

theorem number_of_edges (g : ℕ) : (boundary g).length = 4*g := by
  suffices h : ∀ js : List (Fin g),(js.flatMap block).length = 4 * js.length by
    simpa [boundary] using h (List.finRange g)
  intro js
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [List.flatMap_cons,List.length_append,ih]
    simp [block];omega

/-- The explicit presentation in terms of the ordered product of commutators. -/
def relation (g : ℕ) : FreeGroup (Handle g) :=
  ((List.finRange g).map fun j ↦ comm (FreeGroup.of (j,false)) (FreeGroup.of (j,true))).prod

abbrev GroupOf (g : ℕ) := PresentedGroup ({relation g} : Set (FreeGroup (Handle g)))
abbrev Model (g : ℕ) := Rose.Complex (boundary g)
def origin (g : ℕ) : Model g := point (boundary g)

theorem relations_eq (g : ℕ) : rels (boundary g) = {relation g} := by
  unfold rels boundary relation
  rw [word_blocks]

def fundamental (g : ℕ) : GroupOf g ≃* Pi1 (Model g) (origin g) := by
  unfold GroupOf
  rw [← relations_eq]
  exact presentation _

theorem relation_holds (g : ℕ) :
    ((List.finRange g).map fun j ↦ comm (generator (boundary g) (j,false))
      (generator (boundary g) (j,true))).prod = 1 := by
  rw [← word_blocks]
  exact only_relation (boundary g)

/-- This version retains the actual generator loops in the conclusion. -/
theorem assignment (k : Handle g → G)
    (h : ((List.finRange g).map fun j ↦ comm (k (j,false)) (k (j,true))).prod = 1) :
    ∃! φ : Pi1 (Model g) (origin g) →* G,∀ i,φ (generator (boundary g) i) = k i := by
  rw [← word_blocks] at h
  obtain ⟨φ,hφ⟩ := realise_complex (boundary g) k h
  exact ⟨φ,hφ,fun _ hψ ↦ hom_ext _ (fun i ↦ (hψ i).trans (hφ i).symm)⟩

open scoped ContinuousMap

/-- The group computation also applies to a homotopy equivalent model. -/
def transport (e : X ≃ₕ Y) (x : X) : Pi1 X x ≃* Pi1 Y (e x) :=
  let E := FundamentalGroupoidFunctor.equivOfHomotopyEquiv e
  MulEquiv.ofBijective (induced e.toFun x)
    (by
      constructor
      · intro a b h
        apply MulOpposite.unop_injective
        apply CategoryTheory.End.ext
        exact E.fullyFaithfulFunctor.map_injective
          (X := FundamentalGroupoid.mk x) (Y := FundamentalGroupoid.mk x)
          (congrArg (fun p ↦ p.unop.asHom) h)
      · intro y
        obtain ⟨p,hp⟩ := E.fullyFaithfulFunctor.map_surjective
          (X := FundamentalGroupoid.mk x) (Y := FundamentalGroupoid.mk x) y.unop.asHom
        exact ⟨MulOpposite.op (FundamentalGroup.fromPath p),
          congrArg (fun q ↦ MulOpposite.op (FundamentalGroup.fromPath q)) hp⟩)

/-- ANNS I.7.7. The topological input is a genus presentation of the
space as in §8.4. No hypothesis concerns its fundamental group. -/
def example_I_7_7 (g : ℕ) (e : X ≃ₕ Model g) (x : X) :
    Pi1 X x ≃* GroupOf g :=
  let : PathConnectedSpace (Model g) := Rose.connected _
  (transport e x).trans ((mini_7_1_iii (e x) (origin g)).trans (fundamental g).symm)

end Surface

end ANNS.AlgebraicTopology.Cell
