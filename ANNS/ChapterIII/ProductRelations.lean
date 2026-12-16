module

public import ANNS.ChapterIII.PolynomialRelations

/-! # ANNS III.1.42. Version on the actual structure sheaf of an open product -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.Holomorphic
open Filter Set
open scoped Topology
open Oka.AnalyticSheaf
open Coherence
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω : Opens E} {U W : Opens Ω} {p : Ω}

open Oka (HolGerm)
variable {I : Type} {V : Opens E} {D : Opens ℂ}

def box (V : Opens E) (D : Opens ℂ) : Opens (E × ℂ) :=
  ⟨(V : Set E) ×ˢ (D : Set ℂ),V.isOpen.prod D.isOpen⟩

def global (Ω : Opens E) (g : E → ℂ) (hg : AnalyticOnNhd ℂ g Ω) : Coeff (sheaf Ω) ⊤ :=
  sectionOfAnalytic Ω ⊤ g (by rw [ambientOpen_top]; exact hg)

theorem global_value (Ω : Opens E) (g : E → ℂ) (hg : AnalyticOnNhd ℂ g Ω) (x : Ω) :
    sectionValue (D := Ω) (U := ⊤) (E := E) ⟨x,trivial⟩ (global Ω g hg) = g x := rfl

def polynomialSection (D : Opens ℂ) (P : Polynomial (Hol V)) :
    Coeff (sheaf (box V D)) ⊤ :=
  global (box V D) (polynomialFunction P)
    (fun z h ↦ polynomialFunction_analytic P ⟨z.1,h.1⟩ z.2)

abbrev basePoint (x : box V D) : V := ⟨x.val.1,x.property.1⟩

theorem polynomialSection_value (P : Polynomial (Hol V)) (x : box V D) :
    sectionValue (D := box V D) (U := ⊤) (E := E × ℂ) ⟨x,trivial⟩ (polynomialSection D P) =
      (P.map (eval (basePoint x))).eval x.val.2 :=
  polynomialFunction_apply P (basePoint x) _

/-- Semilinear transport of the span of an arbitrary family of tuples. -/
theorem map_span {A B : Type} [Ring A] [Ring B] (e : A ≃+* B)
    (S : Set (I → A)) {y : I → A} (h : y ∈ Submodule.span A S) :
    (fun i ↦ e (y i)) ∈ Submodule.span B ((fun r i ↦ e (r i)) '' S) := by
  induction h using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x,hx,rfl⟩
  | zero =>
    have he : (fun i : I ↦ e ((0 : I → A) i)) = 0 := funext fun _ ↦ map_zero _
    rw [he]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    simp only [Pi.add_apply,map_add]
    exact Submodule.add_mem _ hx hy
  | smul c y _ hy =>
    simp only [Pi.smul_apply,smul_eq_mul,map_mul]
    exact Submodule.smul_mem _ (e c) hy

theorem span_equiv {A B : Type} [Ring A] [Ring B] (e : A ≃+* B) (S : Set (I → B))
    (y : I → A) :
    (fun i ↦ e (y i)) ∈ Submodule.span B S ↔
      y ∈ Submodule.span A ((fun r i ↦ e.symm (r i)) '' S) := by
  constructor
  · intro h
    simpa only [RingEquiv.symm_apply_apply] using map_span e.symm S h
  · intro h
    have k := map_span e _ h
    simpa only [image_image, RingEquiv.apply_symm_apply, Set.image_id'] using k

variable [FiniteDimensional ℂ E]

theorem global_germ (p : Ω) (g : E → ℂ) (hg : AnalyticOnNhd ℂ g Ω) :
    stalkEquiv p (germR (sheaf Ω) trivial (global Ω g hg)) =
      Oka.germAt g p.val (hg p.val p.property) := by
  rw [stalkEquiv_germ]
  exact sectionAt_ofAnalytic _ _ _

abbrev polynomialSectionGerm (x : box V D) (P : Polynomial (Hol V)) :=
  germR (sheaf (box V D)) (x := x) trivial (polynomialSection D P)

theorem polynomialSection_germ (P : Polynomial (Hol V)) (x : box V D) :
    stalkEquiv x (polynomialSectionGerm x P) = polynomialGerm P (basePoint x) x.val.2 :=
  global_germ x _ _

variable [Fintype I]

/-- Polynomial tuples as elements of the actual stalk of the structure sheaf. -/
def boundedAt (P : I → Polynomial (Hol V)) (N : ℕ) (x : box V D) :
    Set (I → ringAt (sheaf (box V D)) x) :=
  (fun r i ↦ (stalkEquiv x).symm (r i)) '' boundedRelations P N (basePoint x) x.val.2

theorem span_on_product (P : I → Polynomial (Hol V)) {N : ℕ} (k : I)
    (hP : ∀ i, (P i).natDegree ≤ N) (hm : (P k).Monic) (hk : (P k).natDegree = N)
    (x : box V D) (g : I → ringAt (sheaf (box V D)) x) :
    (∑ i, g i * polynomialSectionGerm x (P i)) = 0 ↔
      g ∈ Submodule.span (ringAt (sheaf (box V D)) x) (boundedAt P N x) := by
  rw [boundedAt, ← span_equiv, ← span_polynomial_relations P k hP hm hk,
    ← (stalkEquiv x).injective.eq_iff]
  simp only [map_sum,map_mul,polynomialSection_germ,map_zero,mul_comm]

end ANNS.ChapterIII.Holomorphic
