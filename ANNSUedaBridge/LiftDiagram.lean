module

public import ANNSUedaBridge.LiftDegree

/-! # ANNS IV.8.8. Transverse comparison diagrams and permissible jets -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open scoped Classical
open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open QuotientCoherence Coherence LocRingSpC
open JetTopology.FormalPrinciple.Change
open Tower JetStage
namespace ComparisonJet


variable {ι : Type} [SmallCategory ι] {A : ANM} {r m n : ℕ}

scoped instance coordAlgebra (A : ANM) (n : ℕ) : Algebra ℂ (Coord A n) :=
  (coeff A n).toAlgebra

/-- Tuples of sections of the ambient structure sheaf, before truncating. -/
abbrev Ambient (A : ANM) (r : ℕ) := Fin r → Ringed.Sections A.X.space ⊤

def Generators (A : ANM) (w : Ambient A r) : Prop :=
  ∀ p : A.I.base, Ideal.span (Set.range (fun i =>
    germAt A.X (x:=p.val) (U:=⊤) trivial (w i))) = A.I.atPoint p.val

def initial (A : ANM) (n : ℕ) (w : Ambient A r) : Tuple A r n :=
  fun i => pull (A.jetIn n) (w i)

theorem project_initial (h : m ≤ n) (w : Ambient A r) :
    project A h (initial A n w) = initial A m w :=
  funext fun i => cut_initial h (w i)

theorem value_initial (p : A.I.base) (w : Ambient A r) (i : Fin r) :
    value A n p (initial A n w i) =
      Tower.take (A.I.atPoint p.val) n (germAt A.X (x:=p.val) (U:=⊤) trivial (w i)) := by
  apply (analyticStalk A.I n p).injective
  rw [value_germ]
  exact (pullAt_germ (A.jetIn n) (x:=centerPoint A.I n p) (y:=p.val)
    rfl (B:=⊤) trivial (w i)).symm

theorem Generators.zero {w : Ambient A r} (h : Generators A w) : initial A 0 w = 0 := by
  funext i
  apply coord_ext
  intro p
  rw [value_initial,Pi.zero_apply,map_zero]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  rw [zero_add,pow_one,← h p]
  exact Ideal.subset_span (Set.mem_range_self i)

/-- All arrows are retained, including the prescribed restrictions. The subgroup
and permitted directions are tested on the chosen independent objects. -/
structure Diagram (ι : Type) [SmallCategory ι] (r : ℕ) where
  source : ι ⥤ ANM
  matrix : ∀ {j k : ι}, (j ⟶ k) → (Matrix (Fin r) (Fin r) ℂ)ˣ
  independent : Set ι
  w : ∀ j, Ambient (source.obj j) r
  generates : ∀ j, Generators (source.obj j) (w j)
  group : ∀ j, Subgroup (CategoryTheory.Aut (source.obj j))
  directions : ∀ j n, Submodule ℂ (Tuple (source.obj j) r n)

namespace Diagram

variable (D : Diagram ι r)

abbrev Family (n : ℕ) := ∀ j, Tuple (D.source.obj j) r n

def start (n : ℕ) : D.Family n := fun j => initial (D.source.obj j) n (D.w j)

def trunc (h : m ≤ n) (x : D.Family n) : D.Family m :=
  fun j => project (D.source.obj j) h (x j)

def Natural (x : D.Family n) : Prop :=
  ∀ {j k : ι} (a : j ⟶ k), reindex (D.source.map a) n (x k) =
    linear (D.matrix a).val (coeff (D.source.obj j) n) (x j)

/-- A component must be obtained by an allowed inverse source change. -/
def Permitted (x : D.Family n) : Prop :=
  ∀ j ∈ D.independent, ∃ g : D.group j,
    x j = reindex g.val.asIso.inv n (D.start n j)

def Fixed (x : D.Family n) : Prop :=
  ∀ h : 1 ≤ n, D.trunc h x = D.start 1

/-- Natural comparisons with the prescribed first part at a finite order. -/
def T (n : ℕ) := {x : D.Family n // D.Permitted x ∧ D.Fixed x ∧ D.Natural x}

theorem trunc_self (x : D.Family n) : D.trunc (le_refl n) x = x :=
  funext fun j => project_self (x j)

theorem trunc_twice {l : ℕ} (i : l ≤ m) (h : m ≤ n) (x : D.Family n) :
    D.trunc i (D.trunc h x) = D.trunc (i.trans h) x :=
  funext fun j => project_twice i h (x j)

theorem trunc_start (h : m ≤ n) : D.trunc h (D.start n) = D.start m :=
  funext fun j => project_initial h (D.w j)

theorem trunc_natural (h : m ≤ n) {x : D.Family n} (e : D.Natural x) :
    D.Natural (D.trunc h x) := by
  intro j k a
  have u := congrArg (project (D.source.obj j) h) (e a)
  rw [project_reindex,project_linear] at u
  exact u

theorem trunc_permitted (h : m ≤ n) {x : D.Family n} (e : D.Permitted x) :
    D.Permitted (D.trunc h x) := by
  intro j hj
  obtain ⟨g,hg⟩ := e j hj
  refine ⟨g,?_⟩
  unfold trunc
  rw [hg,project_reindex]
  exact congrArg (reindex g.val.asIso.inv m) (congrFun (D.trunc_start h) j)

theorem trunc_fixed (h : m ≤ n) {x : D.Family n} (e : D.Fixed x) :
    D.Fixed (D.trunc h x) := by
  intro i
  rw [trunc_twice,e (i.trans h)]

def restrict (h : m ≤ n) (x : D.T n) : D.T m :=
  ⟨D.trunc h x.val,D.trunc_permitted h x.property.1,D.trunc_fixed h x.property.2.1,
    D.trunc_natural h x.property.2.2⟩

theorem zero_part (h : 1 ≤ n) {x : D.Family n} (e : D.Fixed x) (j : ι) :
    project (D.source.obj j) (Nat.zero_le n) (x j) = 0 := by
  have he := congrArg (D.trunc (Nat.zero_le 1)) (e h)
  rw [trunc_twice,trunc_start] at he
  exact (congrFun he j).trans ((D.generates j).zero)

end Diagram

end ComparisonJet
end
end ANNS.ChapterIV
