module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Algebra.Category.ModuleCat.Presheaf
public import Mathlib.Topology.Sheaves.Forget
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.Topology.Sheaves.LocallySurjective
public import Mathlib.Topology.Sheaves.LocalPredicate

@[expose] public section
/-! Locally holomorphic functions on open sets, realized by a sheaf of rings.
We keep the model with local representatives to allow later restriction to subsets. -/

open Set Filter TopologicalSpace CategoryTheory Opposite
open scoped Topology Manifold ContDiff
namespace Oka.Conormal
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]

structure ScalarRepresentative (Z : Set X) (U : Opens Z) where
  domain : Set X
  isOpen : IsOpen domain
  contains : ∀ p : U, (p.val : X) ∈ domain
  func : X → ℂ
  holomorphic : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ func domain

namespace ScalarRepresentative
variable {Z : Set X} {U V : Opens Z}

def restrict (A : ScalarRepresentative (E := E) Z V) (i : U ⟶ V) :
    ScalarRepresentative (E := E) Z U where
  domain := A.domain
  isOpen := A.isOpen
  contains p := A.contains ⟨p.val, i.le p.property⟩
  func := A.func
  holomorphic := A.holomorphic

def const (Z : Set X) (U : Opens Z) (c : ℂ) : ScalarRepresentative (E := E) Z U where
  domain := univ
  isOpen := isOpen_univ
  contains _ := mem_univ _
  func := fun _ => c
  holomorphic := contMDiffOn_const

def add (A : ScalarRepresentative (E := E) Z U) (B : ScalarRepresentative (E := E) Z V) :
    ScalarRepresentative (E := E) Z (U ⊓ V) where
  domain := A.domain ∩ B.domain
  isOpen := A.isOpen.inter B.isOpen
  contains p := ⟨A.contains ⟨p.val, p.property.1⟩, B.contains ⟨p.val, p.property.2⟩⟩
  func := A.func + B.func
  holomorphic := (A.holomorphic.mono inter_subset_left).add (B.holomorphic.mono inter_subset_right)

def mul (A : ScalarRepresentative (E := E) Z U) (B : ScalarRepresentative (E := E) Z V) :
    ScalarRepresentative (E := E) Z (U ⊓ V) where
  domain := A.domain ∩ B.domain
  isOpen := A.isOpen.inter B.isOpen
  contains p := ⟨A.contains ⟨p.val, p.property.1⟩, B.contains ⟨p.val, p.property.2⟩⟩
  func := A.func * B.func
  holomorphic := (A.holomorphic.mono inter_subset_left).mul (B.holomorphic.mono inter_subset_right)

def neg (A : ScalarRepresentative (E := E) Z U) : ScalarRepresentative (E := E) Z U where
  domain := A.domain
  isOpen := A.isOpen
  contains := A.contains
  func := -A.func
  holomorphic := A.holomorphic.neg

end ScalarRepresentative
end
end Oka.Conormal

namespace Oka.AnalyticSheaf
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]

abbrev Fibre (D : Opens X) (Z : Set D) (p : D) := PLift (p ∈ Z) → ℂ
abbrev Representative (D : Opens X) (U : Opens D) :=
  Conormal.ScalarRepresentative (E := E) (D : Set X) U

def Representative.values {D : Opens X} (Z : Set D) {U : Opens D}
    (A : Representative (E := E) D U) : ∀ p : U, Fibre D Z p.val :=
  fun p _ => A.func (p.val : X)

def prelocal (D : Opens X) (Z : Set D) :
    TopCat.PrelocalPredicate (X := TopCat.of D) (Fibre D Z) where
  pred {U} s := ∃ A : Representative (E := E) D U, A.values Z = s
  res i s hs := by
    obtain ⟨A, rfl⟩ := hs
    exact ⟨A.restrict i, rfl⟩

def localPredicate (D : Opens X) (Z : Set D) :
    TopCat.LocalPredicate (X := TopCat.of D) (Fibre D Z) :=
  (prelocal (E := E) D Z).sheafify

def typeSheaf (D : Opens X) (Z : Set D) : TopCat.Sheaf (Type _) (TopCat.of D) :=
  TopCat.subsheafToTypes (localPredicate (E := E) D Z)

theorem local_add (D : Opens X) (Z : Set D) {U : Opens D}
    {a b : ∀ p : U, Fibre D Z p.val}
    (ha : (localPredicate (E := E) D Z).pred a)
    (hb : (localPredicate (E := E) D Z).pred b) :
    (localPredicate (E := E) D Z).pred (a + b) := by
  apply (prelocal (E := E) D Z).sheafify_inductionOn₂'
    (prelocal (E := E) D Z) (prelocal (E := E) D Z) (fun a b => a + b) ?_ ha hb
  intro U V a b ha hb
  obtain ⟨A, rfl⟩ := ha
  obtain ⟨B, rfl⟩ := hb
  exact ⟨A.add B, rfl⟩

theorem local_mul (D : Opens X) (Z : Set D) {U : Opens D}
    {a b : ∀ p : U, Fibre D Z p.val}
    (ha : (localPredicate (E := E) D Z).pred a)
    (hb : (localPredicate (E := E) D Z).pred b) :
    (localPredicate (E := E) D Z).pred (a * b) := by
  apply (prelocal (E := E) D Z).sheafify_inductionOn₂'
    (prelocal (E := E) D Z) (prelocal (E := E) D Z) (fun a b => a * b) ?_ ha hb
  intro U V a b ha hb
  obtain ⟨A, rfl⟩ := ha
  obtain ⟨B, rfl⟩ := hb
  exact ⟨A.mul B, rfl⟩

theorem local_neg (D : Opens X) (Z : Set D) {U : Opens D}
    {a : ∀ p : U, Fibre D Z p.val} (ha : (localPredicate (E := E) D Z).pred a) :
    (localPredicate (E := E) D Z).pred (-a) := by
  apply (prelocal (E := E) D Z).sheafify_inductionOn' (fun a => -a) ?_ ha
  intro U a ha
  obtain ⟨A, rfl⟩ := ha
  exact ⟨A.neg, rfl⟩

def sections (D : Opens X) (Z : Set D) (U : Opens D) :
    Subring (∀ p : U, Fibre D Z p.val) where
  carrier := {s | (localPredicate (E := E) D Z).pred (U := U) s}
  zero_mem' := TopCat.PrelocalPredicate.sheafifyOf (P := prelocal (E := E) D Z)
    ⟨Conormal.ScalarRepresentative.const (E := E) (D : Set X) U 0, rfl⟩
  one_mem' := TopCat.PrelocalPredicate.sheafifyOf (P := prelocal (E := E) D Z)
    ⟨Conormal.ScalarRepresentative.const (E := E) (D : Set X) U 1, rfl⟩
  add_mem' := local_add D Z
  mul_mem' := local_mul D Z
  neg_mem' := local_neg D Z

abbrev Section (D : Opens X) (Z : Set D) (U : Opens D) :=
  ↥(sections (E := E) D Z U)

def restriction (D : Opens X) (Z : Set D) {U V : Opens D} (i : U ⟶ V) :
    Section (E := E) D Z V →+* Section (E := E) D Z U where
  toFun a := ⟨fun p => a.val ⟨p.val, i.le p.property⟩,
    (localPredicate (E := E) D Z).res i a.val a.property⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def ringPresheaf (D : Opens X) (Z : Set D) : (Opens D)ᵒᵖ ⥤ RingCat where
  obj U := RingCat.of (Section (E := E) D Z U.unop)
  map i := RingCat.ofHom (restriction D Z i.unop)
  map_id _ := by ext a p h; rfl
  map_comp _ _ := by ext a p h; rfl

def ringSheaf (D : Opens X) (Z : Set D) : TopCat.Sheaf RingCat (TopCat.of D) :=
  ⟨ringPresheaf (E := E) D Z, by
    apply (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget RingCat)
      (X := TopCat.of D) (ringPresheaf (E := E) D Z)).mpr
    exact (typeSheaf (E := E) D Z).property⟩

/-- The sheaf O_D of actual locally holomorphic functions on D. -/
abbrev structureSheaf (D : Opens X) := ringSheaf (E := E) D Set.univ

def ofRepresentative {D : Opens X} (Z : Set D) {U : Opens D}
    (A : Representative (E := E) D U) : Section (E := E) D Z U :=
  ⟨A.values Z, TopCat.PrelocalPredicate.sheafifyOf (P := prelocal (E := E) D Z) ⟨A, rfl⟩⟩

attribute [local instance] Classical.propDecidable

def ambientOpen (D : Opens X) (U : Opens D) : Opens X :=
  ⟨Subtype.val '' (U : Set D), D.isOpen.isOpenMap_subtypeVal _ U.isOpen⟩

@[simp] theorem ambientOpen_top (D : Opens X) : ambientOpen D ⊤ = D := by
  ext x
  simp [ambientOpen]

@[simp] theorem mem_ambientOpen (D : Opens X) (U : Opens D) (p : D) :
    (p : X) ∈ ambientOpen D U ↔ p ∈ U := by
  simp [ambientOpen]

def functionOfSection (D : Opens X) (U : Opens D) (s : Section (E := E) D univ U) : X → ℂ :=
  fun x => if hx : x ∈ D then
    if hu : (⟨x, hx⟩ : D) ∈ U then s.val ⟨⟨x, hx⟩, hu⟩ ⟨mem_univ _⟩ else 0
    else 0

@[simp] theorem functionOfSection_at (D : Opens X) (U : Opens D)
    (s : Section (E := E) D univ U) (p : U) :
    functionOfSection D U s (p.val : X) = s.val p ⟨mem_univ _⟩ := by
  simp only [functionOfSection, dite_eq_left p.val.property, dite_eq_left p.property]

theorem functionOfSection_holomorphic (D : Opens X) (U : Opens D)
    (s : Section (E := E) D univ U) :
    ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ (functionOfSection D U s) (ambientOpen D U) := by
  rintro x ⟨p, hp, rfl⟩
  obtain ⟨V, hpV, i, A, hA⟩ := s.property ⟨p, hp⟩
  apply ((A.holomorphic.contMDiffAt (A.isOpen.mem_nhds (A.contains ⟨p, hpV⟩))).congr_of_eventuallyEq
    ?_).contMDiffWithinAt
  filter_upwards [(ambientOpen D V).isOpen.mem_nhds ⟨p, hpV, rfl⟩] with y hy
  obtain ⟨q, hq, rfl⟩ := hy
  rw [functionOfSection_at D U s ⟨q, i.le hq⟩]
  exact (congrFun (congrFun hA ⟨q, hq⟩) ⟨mem_univ _⟩).symm

def sectionOfFunction (D : Opens X) (U : Opens D) (f : X → ℂ)
    (hf : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ f (ambientOpen D U)) :
    Section (E := E) D univ U :=
  ofRepresentative univ {
    domain := ambientOpen D U
    isOpen := (ambientOpen D U).isOpen
    contains p := ⟨p.val, p.property, rfl⟩
    func := f
    holomorphic := hf }

theorem sectionOfFunction_spec (D : Opens X) (U : Opens D) (f : X → ℂ)
    (hf : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ f (ambientOpen D U)) (p : U) :
    (sectionOfFunction D U f hf).val p ⟨mem_univ _⟩ = f p.val := rfl

end
end Oka.AnalyticSheaf
