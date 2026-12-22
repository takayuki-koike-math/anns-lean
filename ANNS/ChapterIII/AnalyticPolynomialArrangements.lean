module

public import ANNS.ChapterIII.CoordinatePolynomialArrangements
public import ANNS.ChapterIII.AnalyticDiagonalSystems

/-! # III.2.55 for polynomial hypersurfaces and closed spaces in the same model -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

open Set Function Topology Filter TopologicalSpace ANNS.ChapterII.Ringed
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry

open ANNS.ChapterIII.ComplexTangent Triangulations CoordinatePolynomial

/-- The ambient space may itself be a singular polynomial locus inside V. -/
theorem theorem_2_55_embedded_polynomials {R : LocRingSpC} {m : ℕ} {A : Set R.space}
    {I J : Type} [Fintype I] {P : I → Polynomial ℂ} {F : J → Set (I → ℂ)}
    {V : Set (I → ℂ)} {e : R.space → V}
    (h : IsComplexSpace R) (hv : IsOpen V) (he : IsClosedEmbedding e)
    (hp : ∀ i, 0 < (P i).natDegree) (hf : ∀ j, Flat (F j)) (hl : LocallyFinite F)
    (hr : Detected F (evalMap P ∘ Subtype.val) (range e))
    (ha : AnalyticSubset R A) {B : Fin m → Set (vanishing R A).base}
    (hb : ∀ j, AnalyticSubset (vanishing R A).object (B j))
    (da : Detected F (evalMap P ∘ Subtype.val ∘ e) A)
    (db : ∀ j, Detected F (evalMap P ∘ Subtype.val ∘ e) ((vanishing R A).j '' B j)) :
    Triangulates A (fun j => (vanishing R A).j '' B j) := by
  let := h.hausdorff
  obtain ⟨_,T,ht⟩ := domain_cells hv.isOpenEmbedding_subtypeVal hp hf hl
  obtain ⟨U,hu⟩ := (ht _ he.isClosed_range hr).embedded_cells he.isEmbedding
  have hc := (proper hp).continuous.comp (continuous_subtypeVal (p := (· ∈ V)))
  have step (S : Set R.space) (hs : IsClosed S)
      (hd : Detected F (evalMap P ∘ Subtype.val ∘ e) S) : OnFaces U S := by
    refine ⟨hs,fun {x y} hy => hd ?_⟩
    intro i
    have hi := ht _ ((hf i).closed.preimage hc) (Detected.test i)
    exact ⟨hi.shared (hu hy),hi.shared (hu hy.symm)⟩
  refine (step _ (analytic_closed ha) da).triangulates (fun j =>
    step _ (analytic_closed (IdealComparison.image_analytic _ (B j)
      (finite_vanishing h ha) (hb j))) (db j)) ?_
  rintro j _ ⟨y,_,rfl⟩
  exact (support_vanishing ha).le y.property

namespace PolynomialSystem

variable {k m : ℕ} (V : Opens (H k)) (P : Fin k → Polynomial ℂ)

def locus (a : Fin k → ℂ) (c : ℂ) : Set V :=
  {x | (∑ i, a i * (P i).eval (x.val i)) = c}

abbrev ideal (a : Fin k → ℂ) (c : ℂ) :=
  vanishing (Atlas.domain V).object (locus V P a c)

def trace (a : Fin k → ℂ) (c : ℂ) (b : Fin k → ℂ) (d : ℂ) :
    Set (ideal V P a c).base :=
  (ideal V P a c).j ⁻¹' locus V P b d

theorem analytic (a : Fin k → ℂ) (c : ℂ) :
    AnalyticSubset (Atlas.domain V).object (locus V P a c) := by
  apply Branches.analytic_all.mpr
  intro (x : V)
  let f := fun y : H k => (∑ i, a i * (P i).eval (y i)) - c
  apply Branches.of_good_single (L := Atlas.domain V) (g := fun y => f y.val)
  · apply (Atlas.domain_iff (u := f) (fun _ => rfl)).mpr
    change AnalyticAt ℂ (fun y : H k => (∑ i, a i * (P i).eval (y i)) - c) x.val
    refine AnalyticAt.sub ?_ analyticAt_const
    refine Finset.analyticAt_fun_sum _ (f := fun i (y : H k) => a i * (P i).eval (y i)) ?_
    intro i _
    have hi : AnalyticAt ℂ (fun y : H k => y i) x.val :=
      (analyticAt_pi_iff (f := fun j (y : H k) => y j)).mp analyticAt_id i
    have heval : AnalyticAt ℂ ((P i).eval ∘ (fun y : H k => y i)) x.val :=
      AnalyticAt.comp (AnalyticOnNhd.eval_polynomial (P i) _ (mem_univ _)) hi
    exact analyticAt_const.mul heval
  exact Eventually.of_forall fun _ => sub_eq_zero.symm

/-- Each variable uses a fixed, arbitrary nonconstant univariate polynomial.
The coefficients, levels, number of equations and open domain are arbitrary. -/
theorem theorem_2_55 (hp : ∀ i, 0 < (P i).natDegree) (a : Fin k → ℂ) (c : ℂ)
    (b : Fin m → Fin k → ℂ) (d : Fin m → ℂ) :
    AnalyticSubset (Atlas.domain V).object (locus V P a c) ∧
    (∀ j, AnalyticSubset (ideal V P a c).object (trace V P a c (b j) (d j))) ∧
    Triangulates (locus V P a c)
      (fun j => (ideal V P a c).j '' trace V P a c (b j) (d j)) := by
  have ha := analytic V P a c
  refine ⟨ha,fun j => analytic_preimage (analytic V P (b j) (d j)) (ideal V P a c).inclusionMap,?_⟩
  have eq : (fun j => (ideal V P a c).j '' trace V P a c (b j) (d j)) =
      (fun j => locus V P a c ∩ locus V P (b j) (d j)) := by
    funext j
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨(support_vanishing ha).le y.property,hy⟩
    rintro ⟨hx,hy⟩
    exact ⟨⟨x,(support_vanishing ha).ge hx⟩,hy,rfl⟩
  rw [eq]
  exact ambient_system V.isOpen hp a c b d

end PolynomialSystem
end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
