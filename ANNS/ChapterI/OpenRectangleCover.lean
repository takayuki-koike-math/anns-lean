module

public import ANNS.ChapterI.OpenRectangleCube
public import ANNS.ChapterI.NativeCechForms
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-! # A constructed smooth-cube cover of every Euclidean open domain

All contained coordinate rectangles are used. Every finite nonempty
intersection is again a rectangle, with explicit lower and upper endpoints.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function TopologicalSpace

namespace ANNS.OpenRectangle
open NativeCechForms
variable {n : ℕ}

theorem endpoints_of_nonempty (a b : Fin n → ℝ) (h : (domain a b : Set (Fin n → ℝ)).Nonempty) :
    ∀ i,a i<b i := by
  obtain ⟨x,hx⟩ := h
  intro i
  exact (hx i).1.trans (hx i).2

def lower {m : ℕ} (a : Fin (m+1) → Fin n → ℝ) (i : Fin n) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j ↦ a j i)

def upper {m : ℕ} (b : Fin (m+1) → Fin n → ℝ) (i : Fin n) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun j ↦ b j i)

theorem intersection_domain {m : ℕ} (a b : Fin (m+1) → Fin n → ℝ) :
    intersection (fun j ↦ domain (a j) (b j)) id=domain (lower a) (upper b) := by
  ext x
  constructor
  · intro hx i
    exact ⟨(Finset.sup'_lt_iff Finset.univ_nonempty).mpr (fun j _ ↦ (hx j i).1),
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr (fun j _ ↦ (hx j i).2)⟩
  · intro hx j i
    exact ⟨((Finset.sup'_lt_iff Finset.univ_nonempty).mp (hx i).1) j (Finset.mem_univ j),
      ((Finset.lt_inf'_iff Finset.univ_nonempty).mp (hx i).2) j (Finset.mem_univ j)⟩

variable (W : Opens (Fin n → ℝ))

def Index := {z : (Fin n → ℝ) × (Fin n → ℝ) //
  (∀ i,z.1 i<z.2 i) ∧ domain z.1 z.2≤W}

def cover (i : Index W) : Opens (Fin n → ℝ) := domain i.val.1 i.val.2

theorem cover_ambient : ambient (cover W)=W := by
  apply le_antisymm
  · intro x hx
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hx
    exact i.property.2 hi
  · intro x hx
    obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp W.isOpen x hx
    have he : ∀ i : Fin n,x i-r<x i+r := fun i ↦ by linarith
    have hs : domain (fun i ↦ x i-r) (fun i ↦ x i+r)≤W := by
      intro y hy
      apply hball
      rw [Metric.mem_ball,dist_pi_lt_iff hr]
      intro i
      rw [Real.dist_eq,abs_lt]
      have hi := hy i
      constructor <;> linarith
    refine Opens.mem_iSup.mpr ⟨⟨((fun i ↦ x i-r),(fun i ↦ x i+r)),he,hs⟩,?_⟩
    intro i
    constructor <;> linarith

theorem cover_intersection (m : ℕ) (t : Fin (m+1) → Index W) :
    intersection (cover W) t=domain (lower (fun j ↦ (t j).val.1)) (upper (fun j ↦ (t j).val.2)) :=
  intersection_domain (fun j ↦ (t j).val.1) (fun j ↦ (t j).val.2)

theorem cover_intersection_le (m : ℕ) (t : Fin (m+1) → Index W) :
    intersection (cover W) t≤W :=
  fun _ hx ↦ (t 0).property.2 (hx 0)

end ANNS.OpenRectangle
