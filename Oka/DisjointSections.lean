module

public import Oka.SectionCalculus
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-! Gluing sections on pairwise disjoint open sets and shrinking around a finite fibre. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Transfer
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open AnalyticSheaf SiteSections
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat (TopCat.of X)} {S : TopCat.Sheaf RingCat (TopCat.of Y)}
variable {U V W T : Opens Y} {I L K : Type}
variable (f : TopCat.of X ⟶ TopCat.of Y)

variable (M : SheafOfModules R) {D : Opens X}

theorem local_eq {A : I → Opens X} (i : ∀ k, A k ≤ D) (cov : ∀ x ∈ D, ∃ k, x ∈ A k)
    (s t : Sec M D) (he : ∀ k, rst M (i k) s = rst M (i k) t) : s = t := by
  let F : TopCat.Sheaf AddCommGrpCat (TopCat.of X) := (SheafOfModules.toSheaf R).obj M
  exact F.eq_of_locally_eq' A D (fun k => homOfLE (i k))
    (fun x hx => Opens.mem_iSup.mpr (cov x hx)) s t he

theorem empty_eq (hem : ∀ x, x ∉ D) (s t : Sec M D) : s = t :=
  local_eq M (A := fun _ : Empty => D) (fun _ => le_rfl)
    (fun x hx => (hem x hx).elim) s t (fun e => e.elim)

theorem glue {A : I → Opens X} (i : ∀ k, A k ≤ D) (cov : ∀ x ∈ D, ∃ k, x ∈ A k)
    (hd : ∀ k l x, x ∈ A k → x ∈ A l → k = l) (s : ∀ k, Sec M (A k)) :
    ∃ t : Sec M D, ∀ k, rst M (i k) t = s k := by
  let F : TopCat.Sheaf AddCommGrpCat (TopCat.of X) := (SheafOfModules.toSheaf R).obj M
  refine (F.existsUnique_gluing' A D (fun k => homOfLE (i k))
    (fun x hx => Opens.mem_iSup.mpr (cov x hx)) s ?_).exists
  intro k l
  by_cases h : k = l
  · subst k
    rfl
  · exact empty_eq M (D := A k ⊓ A l) (fun x hx => h (hd k l x hx.1 hx.2)) _ _

abbrev pre (U : Opens Y) : Opens X := (Opens.map f).obj U

theorem pre_le (h : V ≤ U) : pre f V ≤ pre f U := fun _ hx => h hx

abbrev Fiber (y : Y) : Set X := {x | f x = y}

/-- The neighbourhood criterion is closedness at y, including for an empty fibre. -/
structure FiniteOver : Prop where
  finite : ∀ y : Y, (Fiber f y).Finite
  closed : ∀ (y : Y) (D : Opens X), (∀ x : Fiber f y, x.val ∈ D) →
    ∃ U : Opens Y, y ∈ U ∧ pre f U ≤ D

variable {f} [T2Space X]

theorem FiniteOver.shrink (h : FiniteOver f) {p : Y} (hp : p ∈ U)
    (D : Fiber f p → Opens X) (hd : ∀ x, x.val ∈ D x) :
    ∃ (V : Opens Y) (_ : V ≤ U) (_ : p ∈ V) (A : Fiber f p → Opens X),
      (∀ x, A x ≤ D x) ∧ (∀ x, A x ≤ pre f V) ∧ (∀ z ∈ pre f V, ∃ x, z ∈ A x) ∧
      (∀ x y z, z ∈ A x → z ∈ A y → x = y) := by
  obtain ⟨N,hN,he⟩ := (h.finite p).t2_separation
  let B (x : Fiber f p) : Opens X := D x ⊓ ⟨N x,(hN x).2⟩
  obtain ⟨W,hpW,hs⟩ := h.closed p (⨆ x, B x) (fun x =>
    Opens.mem_iSup.mpr ⟨x,hd x,(hN x).1⟩)
  let V := W ⊓ U
  refine ⟨V,inf_le_right,⟨hpW,hp⟩,fun x => B x ⊓ pre f V,
    fun _ => inf_le_left.trans inf_le_left,fun _ => inf_le_right,?_,?_⟩
  · intro z hz
    obtain ⟨x,hx⟩ := Opens.mem_iSup.mp (hs (pre_le f (show V ≤ W from inf_le_left) hz))
    exact ⟨x,hx,hz⟩
  · intro x y z hx hy
    exact Subtype.ext (he.elim_set x.property y.property z hx.1.2 hy.1.2)

end Oka.Transfer
