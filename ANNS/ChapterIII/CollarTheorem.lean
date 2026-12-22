module

public import ANNS.ChapterIII.CollarTube

/-! # ANNS III.2.158. The tubular neighbourhood theorem for the given defining function -/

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

/-- The tube can be taken inside any prescribed neighbourhood of the
    compact frontier. No global bound on the dimensions of X is used. -/
theorem tubular [T2Space X] (d : Coordinates A) (g : StrictDefiner A v U)
    (k : IsCompact (frontier (U : Set X))) (n : (frontier (U : Set X)).Nonempty)
    (w : frontier (U : Set X) ⊆ W) : Nonempty (Tube A v U W) := by
  let _ : Nonempty X := ⟨n.choose⟩
  let D := W ⊓ (⟨interior (validSet A v U),isOpen_interior⟩ : Opens X)
  have i : frontier (U : Set X) ⊆ D := fun x hx => ⟨w hx,valid_near g hx⟩
  have t : (D : Set X) ⊆ validSet A v U := fun _ hx => interior_subset hx.2
  obtain ⟨e,h⟩ := switch d g.smooth k (fun _ hx => (g.defines _ hx).1) g.regular
  obtain ⟨r,b⟩ := h.box d k i (fun _ hy => (t hy).1)
  obtain ⟨q,l⟩ := b.restricts k
  refine ⟨{ L := band e D r
            mem := b.around
            compact := q
            inside := fun _ hy => (l hy).1
            valid := fun _ hy => t (l (subset_closure hy))
            width := r
            pos := b.pos
            param := b.param
            zero := b.param_zero
            height := b.param_height
            ambient := e
            realizes := ?_ }⟩
  intro x s
  have m : (x.val,s.val) ∈ strip (frontier (U : Set X)) r :=
    ⟨x.property,Ioo_subset_Icc_self s.property⟩
  have z : e (x.val,s.val) = ((b.param (x,s)).val,0) := Prod.ext rfl (b.height m)
  obtain ⟨p,u⟩ := b.smooth _ m
  exact ⟨b.source m,z,p,z ▸ u⟩

end ANNS.ChapterIII.Bumping.Collar
