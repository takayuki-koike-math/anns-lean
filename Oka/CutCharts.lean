module

public import Oka.FrameGrauert
public import Oka.CutFrechet

/-! A countable Stein basis with finite frames. A section on an arbitrary open is encoded by compatible rows of holomorphic functions. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Cut
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf Montel
variable {X : Type} [TopologicalSpace X] {A : Functions X} {M : SheafOfModules.{0} A.R}
variable {U L V : Opens X} {I J : Type} [Fintype I] [Fintype J]



structure Charts (A : Functions X) (M : SheafOfModules.{0} A.R) where
  B : Type
  count : Countable B
  D : B → Opens X
  J : B → Type
  finite : ∀ b, Fintype (J b)
  g : ∀ b, J b → Sec M (D b)
  cover : ∀ (U : Opens X) p, p ∈ U → ∃ b, p ∈ D b ∧ D b ≤ U
  onto : ∀ b, Function.Surjective (lin (g b) le_rfl)

attribute [instance] Charts.finite Charts.count

theorem charts [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    (a : Atlas A) (h : Coherent A.R M) : Nonempty (Charts A M) := by
  obtain ⟨b,hb,_,ho⟩ := exists_countable_basis X
  let _ : Countable b := hb.to_subtype
  let D (u : b) : Opens X := ⟨u.val,ho.isOpen u.property⟩
  have ex (u : b) (x : D u) : ∃ W : Opens X, x.val ∈ W ∧ W ≤ D u ∧
      ∃ (I : Type) (_ : Fintype I) (s : I → Sec M W), Function.Surjective (lin s le_rfl) := by
    obtain ⟨U,hu,I,fi,g,hg⟩ := Thickening.generating h.1 x.val
    obtain ⟨W,i,hw,H⟩ := a x.val (D u ⊓ U) ⟨x.property,hu⟩
    let j := i.trans (inf_le_right (a := D u) (b := U))
    have he : Spans M g := fun k => hg.expand k
    exact ⟨W,hw,i.trans inf_le_left,I,fi,_,span_solve H h (he.restrict j) le_rfl⟩
  choose W hw he J fj g hg using ex
  choose T c e using fun u : b => isOpen_iUnion_countable
    (fun x : D u => (W u x : Set X)) (fun x => (W u x).isOpen)
  let _ : ∀ u, Countable (T u) := fun u => (c u).to_subtype
  let B := Σ u, T u
  refine ⟨⟨B,inferInstance,fun i => W i.1 i.2,fun i => J i.1 i.2,fun i => fj _ _,
    fun i => g i.1 i.2,?_,fun i => hg _ _⟩⟩
  intro U p hp
  obtain ⟨Z,hZ,hpZ,hZU⟩ := ho.exists_subset_of_mem_open hp U.isOpen
  let u : b := ⟨Z,hZ⟩
  have h' : p ∈ ⋃ x ∈ T u, (W u x : Set X) := by
    rw [e]
    exact mem_iUnion.mpr ⟨⟨p,hpZ⟩,hw _ _⟩
  obtain ⟨x,hx,hp'⟩ := mem_iUnion₂.mp h'
  exact ⟨⟨u,x,hx⟩,hp',(he u x).trans (show D u ≤ U from hZU)⟩

namespace Charts
variable (C : Charts A M)
abbrev ix (U : Opens X) := {b : C.B // C.D b ≤ U}
abbrev Rows (U : Opens X) := ∀ i : C.ix U, Row A.R (C.J i.val) (C.D i.val)
abbrev patch (i : C.ix U) := C.D i.val
abbrev gen (i : C.ix U) := C.g i.val

theorem covers (U : Opens X) (p : X) (hp : p ∈ U) : ∃ i : C.ix U, p ∈ C.patch i := by
  obtain ⟨b,hb,e⟩ := C.cover U p hp
  exact ⟨⟨b,e⟩,hb⟩

def Matches (x : C.Rows U) (y : Sec M U) :=
  ∀ i : C.ix U, lin (C.gen i) le_rfl (x i) = rst M i.property y

def consistent (x : C.Rows U) : Prop :=
  ∀ (i j : C.ix U) (P : Opens X) (a : P ≤ C.patch i) (b : P ≤ C.patch j),
    lin (C.gen i) a (cut a (x i)) = lin (C.gen j) b (cut b (x j))

theorem matched (x : C.Rows U) : C.consistent x ↔ ∃ y, C.Matches x y := by
  constructor
  · intro h
    let F := (SheafOfModules.toSheaf _).obj M
    obtain ⟨y,hy⟩ := Cartan.rr_glue F (fun i : C.ix U => C.patch i) (fun i => i.property)
      (C.covers U) (fun i => lin (C.gen i) le_rfl (x i)) (by
        intro i j P a b
        change rst M a (lin _ _ _) = rst M b (lin _ _ _)
        rw [lin_cut,lin_cut]
        exact h i j P a b)
    exact ⟨y,fun i => (hy i).symm⟩
  · rintro ⟨y,hy⟩ i j P a b
    rw [← lin_cut _ le_rfl,← lin_cut _ le_rfl,hy,hy,rst_rst,rst_rst]

theorem unique {x : C.Rows U} {s t : Sec M U} (h : C.Matches x s) (e : C.Matches x t) :
    s = t :=
  local_eq M (A := fun i : C.ix U => C.patch i) (fun i => i.property)
    (C.covers U) s t (fun i => (h i).symm.trans (e i))

end Charts

end Oka.Grauert.Cut
