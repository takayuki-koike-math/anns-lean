module

public import Oka.GlobalZerosCut

/-! Global finite generation of the vanishing ideal of a compact analytic set in a possibly nonreduced Stein space. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.GlobalZeros
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing Stein.Thickening _root_.Oka.Grauert.Nullstellensatz
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {U V W : Opens Y} {p : Y} {E : Set Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B)
variable {J : Type} [Fintype J]
variable [T2Space Y] [LocallyCompactSpace Y] [SigmaCompactSpace Y]
variable (b : Atlas B) (H : IsStein B) (hs : Coherent S (SheafOfModules.unit S))

include D H hs
theorem global_fg (I : Ideal (Coeff S ⊤)) (hI : I.FG) (g : Coeff S ⊤) :
    g ∈ I ↔ ∀ p, global S p g ∈ Ideal.map (global S p) I := by
  obtain ⟨n,s,e⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hI
  change ideal s = I at e
  rw [← e,global_iff D s g H hs]
  simp only [germ_ideal]

include b
theorem finite_radical (f : J → Coeff S ⊤) (k : IsCompact (zeroSet D f)) :
    (vanishingIdeal D f).FG := by
  let _ := Adic.ring D
  obtain ⟨I,fi,t,U,hU,h⟩ := D.compact_theoremA H (Oka.Grauert.Nullstellensatz.coherent D b hs (analytic D f)) k
  let s (i) : Coeff S ⊤ := (t i).val
  let L := ideal f ⊔ ideal s
  have l : L.FG := (Submodule.fg_span (finite_range f)).sup (Submodule.fg_span (finite_range s))
  have e : L = vanishingIdeal D f := by
    refine le_antisymm (sup_le (Ideal.le_radical.trans (radical_le D f)) ?_) ?_
    · apply Ideal.span_le.mpr
      rintro _ ⟨i,rfl⟩ p hp
      exact eval D (t i) ⟨p,trivial⟩ hp
    intro g hg
    apply (global_fg D H hs L l g).mpr
    intro p
    unfold L
    rw [Ideal.map_sup,germ_ideal,germ_ideal]
    by_cases hp : p ∈ zeroSet D f
    · have e' : idealAt s p = radicalAt D f p := by
        have ht := generators D b f _ h (hU hp)
        change generated (fun i => ρ S (le_top : U ≤ ⊤) (s i)) (hU hp) = _ at ht
        rw [restricted] at ht
        exact ht
      exact (show idealAt s p ≤ idealAt f p ⊔ idealAt s p from le_sup_right)
        (e'.ge (germ_zero_le D b f p (Ideal.mem_map_of_mem _ hg)))
    rw [away D b f p hp,top_sup_eq]
    trivial
  exact e ▸ l

omit [Fintype J] in
theorem finite_zero (a : AnalyticSubset B E) (k : IsCompact E) : (zeroIdeal D E).FG := by
  obtain ⟨I,_,s,rfl⟩ := cut_thick H D hs a k
  exact finite_radical D b H hs s k
end Oka.Grauert.GlobalZeros
