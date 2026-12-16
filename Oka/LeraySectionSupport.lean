module

public import Oka.LerayInterpolation

/-! On a Stein space a coherent module is zero iff its global sections vanish, and has finite-dimensional sections exactly for finite support. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Leray
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Serre ComplexStalk LocalRank
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {V W : Opens Y} {p : Y} {M : SheafOfModules.{0} S}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable (b : Atlas B) (hc : (D.map ⊤).comp c = b.scalars)

theorem zero_support : IsZero M ↔ moduleSupport M = ∅ := by
  constructor
  · intro h
    apply Set.eq_empty_of_forall_notMem
    intro p hp
    refine hp ⟨⊤,trivial,?_⟩
    intro U _ s
    exact congrArg (fun a : M ⟶ M => action a U s) (IsZero.iff_id_eq_zero M |>.mp h)
  · intro h
    apply ZeroOn.global
    intro p
    exact not_not.mp (show p ∉ moduleSupport M by rw [h]; exact notMem_empty _)

variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (H : IsStein B) (hM : Coherent S M)

include H hM D in
omit [SecondCountableTopology Y] in
theorem sections_zero [SigmaCompactSpace Y] : Subsingleton (Sec M ⊤) ↔ IsZero M := by
  constructor
  · intro h
    apply ZeroOn.global
    intro p
    obtain ⟨I,fi,g,U,hp,hg⟩ := D.compact_theoremA H hM (isCompact_singleton (x := p))
    refine ⟨U,hp (mem_singleton p),?_⟩
    intro V i s
    choose W k hw a ha using fun z : V => hg.expand i s z z.property
    apply local_eq _ k (fun z hz => ⟨⟨z,hz⟩,hw _⟩)
    intro z
    rw [rst_zero,← ha]
    exact Finset.sum_eq_zero (fun j _ => by rw [h.elim (g j) 0,rst_zero,rst_zero,smul_zero])
  · intro h
    have i : (⊤ : Opens Y) ≤ offSupport M :=
      fun p _ => show p ∉ moduleSupport M by rw [zero_support.mp h]; exact notMem_empty _
    exact _root_.subsingleton_of_forall_eq 0 (zero_off M i)

include H hM hc

theorem value_bound {E : Set Y} (he : E.Finite) (i : E ⊆ moduleSupport M) :
    let _ := sectionsModule c M
    FiniteDimensional ℂ (Sec M ⊤) → E.ncard ≤ Module.finrank ℂ (Sec M ⊤) := by
  let _ := sectionsModule c M
  let _ := he.fintype
  have h (p : E) : FiniteDimensional ℂ (space D c M p.val) :=
    LocalRank.finite D c M p.val b hc hM.1
  dsimp only
  intro hfin
  apply le_trans _ (LinearMap.finrank_le_finrank_of_surjective (values_onto D c b hc H hM he))
  rw [Module.finrank_pi_fintype,show E.ncard = Fintype.card E from Nat.card_eq_fintype_card]
  calc
    _ = ∑ _ : E, (1 : ℕ) := by simp
    _ ≤ _ := Finset.sum_le_sum fun p _ => Nat.pos_iff_ne_zero.mpr fun e =>
      (size_zero D c M p.val b hc hM.1).mp e (i p.property)

theorem finite_sections_iff :
    let _ := sectionsModule c M
    FiniteDimensional ℂ (Sec M ⊤) ↔ (moduleSupport M).Finite := by
  let _ := sectionsModule c M
  constructor
  · intro h
    by_contra e
    obtain ⟨E,i,he,k⟩ := Set.Infinite.exists_subset_ncard_eq e (Module.finrank ℂ (Sec M ⊤)+1)
    have := value_bound D c b hc H hM he i h
    omega
  · intro h
    let _ := complexModule c M 0
    have := cartan_serre_support_thickening D b c hc h.isCompact hM 0
    exact Module.Finite.of_surjective (zeroEquiv c M).symm.toLinearMap (zeroEquiv c M).symm.surjective
end Oka.Grauert.Leray
