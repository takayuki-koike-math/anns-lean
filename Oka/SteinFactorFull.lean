module

public import Oka.SteinFactorGenerators

/-! Holomorphic descent, stability under open restriction and transfer of generators. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.SteinFactor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan FibrePairs
variable {X Y W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]
variable {A : Functions X} {B : Functions Y} {C : Functions W}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y}
variable {U D : Opens X} {V L : Opens Y}
variable {I : Type} [Fintype I]
variable {j : TopCat.of X ⟶ TopCat.of W} {k : TopCat.of W ⟶ TopCat.of Y}
variable {P Q : Opens W} {w : W}


open Stein.Open Locality

structure FullPull (A : Functions X) (C : Functions W) (j : TopCat.of X ⟶ TopCat.of W) : Prop where
  onto : Function.Surjective j
  lift : ∀ (P : Opens W) (s : Coeff A.R (pre j P)), ∃ t : Coeff C.R P,
    ∀ x : pre j P, A.ev x s = C.ev ⟨j x,x.property⟩ t

theorem Descent.full (h : Descent A j) : FullPull A h.model j :=
  ⟨h.quotient.surjective,fun _ s => ⟨s,fun x => (h.apply x s).symm⟩⟩

variable (h : FullPull A C j)
include h

theorem FullPull.sub (P : Opens W) :
    FullPull (onOpen A (pre j P)) (onOpen C P) (part j P) := by
  constructor
  · intro y
    obtain ⟨x,hx⟩ := h.onto y.val
    exact ⟨⟨x,show j x ∈ P by rw [hx]; exact y.property⟩,Subtype.ext hx⟩
  · intro Q s
    let i := (eq_pre P j Q).ge
    let v := ρ A.R i s
    obtain ⟨t,ht⟩ := h.lift (up P Q) v
    refine ⟨t,fun x => ?_⟩
    let y : pre j (up P Q) := ⟨x.val.val,(up_mem P (part j P x.val)).mpr x.property⟩
    exact (A.res i y s).symm.trans (ht y)

def FullPull.descend (k : TopCat.of W ⟶ TopCat.of Y) (v : Map A B (j ≫ k)) :
    Map C B k := by
  apply Map.ofPull
  intro V s
  obtain ⟨t,ht⟩ := h.lift (pre k V) (pull v.ringMap V s)
  refine ⟨t,fun y => ?_⟩
  obtain ⟨y,hy⟩ := y
  obtain ⟨x,rfl⟩ := h.onto y
  exact (ht ⟨x,hy⟩).symm.trans (v.ev s ⟨x,hy⟩)

theorem FullPull.generators (u : Map A C j)
    {s : I → Coeff A.R (pre (j ≫ k) V)} (hs : Generates A B (j ≫ k) V s) :
    ∃ t : I → Coeff C.R (pre k V), Generates C B k V t := by
  choose t ht using fun i => h.lift (pre k V) (s i)
  refine ⟨t,?_⟩
  intro L i v p hp
  obtain ⟨D,l,hd,a,ha⟩ := hs L i (pull u.ringMap _ v) p hp
  refine ⟨D,l,hd,a,?_⟩
  rintro ⟨w,hw⟩
  obtain ⟨x,rfl⟩ := h.onto w
  have e := ha ⟨x,hw⟩
  refine (u.ev v ⟨x,l hw⟩).symm.trans (e.trans (Finset.sum_congr rfl fun r _ => ?_))
  exact congrArg (B.ev ⟨k (j x),hw⟩ (a r) * ·) (ht r ⟨x,i (l hw)⟩)
end Oka.Grauert.SteinFactor
