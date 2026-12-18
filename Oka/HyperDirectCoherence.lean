module

public import Oka.HyperRelativeCoherence

/-! Leray coherence for a single coherent sheaf, including the filtration on the actual higher direct image. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed
open scoped Classical
namespace Oka.Grauert.Ringed.IsComplexSpace
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 168000
universe w w' w''
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y} {σ : Arrow R S f}
variable {Z : Type} [TopologicalSpace Z]
variable {L : TopCat.Sheaf RingCat.{0} (TopCat.of Z)}
variable {k : TopCat.of Y ⟶ TopCat.of Z} {η : Arrow S L k}
variable {d : ℂ →+* Coeff R ⊤} {c : ℂ →+* Coeff S ⊤} {e : ℂ →+* Coeff L ⊤}
variable (a : IsComplexSpace R d) (b : IsComplexSpace S c) (z : IsComplexSpace L e)
variable (m : ComplexMap σ d c) (u : ComplexMap η c e)
variable [HasDerivedCategory.{w} (SheafOfModules.{0} R)]
variable [HasDerivedCategory.{w'} (SheafOfModules.{0} S)]
variable [HasDerivedCategory.{w''} (SheafOfModules.{0} L)]
variable [T2Space Y] {M : SheafOfModules.{0} R}

include a b z m u

theorem leray_second (p : ProperSupport (f ≫ k) M)
    (s : SeparatedOnSupport f M) (t : Coherent R M) (x : ℤ × ℤ) :
    Coherent L (((directSequence σ η M).page 2).X x) := by
  let _ := b.analytic.locallyCompact
  obtain ⟨i,j⟩ := x
  by_cases l : i < 0 ∨ j < 0
  · exact z.stable_coherent.zero (first_quadrant (direct σ) (direct η) M 2 i j le_rfl l)
  obtain ⟨i,rfl⟩ : ∃ v : ℕ, i = (v : ℤ) := ⟨i.toNat,by omega⟩
  obtain ⟨j,rfl⟩ : ∃ v : ℕ, j = (v : ℤ) := ⟨j.toNat,by omega⟩
  have pf : ProperSupport f M := proper_first (g := k) p
  have pg : ProperSupport k (((direct σ).rightDerived j).obj M) :=
    closed_restrict (proper_second (f := f) (g := k) p)
      (support_closed _) (support_direct σ pf j)
  exact z.stable_coherent.of_iso (directTerm σ η M i j)
    (b.grauert_support z u pg (a.grauert_on_support b m pf s t j) i)

theorem leray_pages (p : ProperSupport (f ≫ k) M)
    (s : SeparatedOnSupport f M) (t : Coherent R M) (r : ℤ) (hr : 2 ≤ r) (x : ℤ × ℤ) :
    Coherent L (((directSequence σ η M).page r hr).X x) :=
  z.stable_coherent.pages _ (a.leray_second b z m u p s t) r hr x

theorem leray_filtration (p : ProperSupport (f ≫ k) M)
    (s : SeparatedOnSupport f M) (t : Coherent R M) (n : ℕ) (q : ℤ) :
    Coherent L ((directLimit σ η M n).obj q) ∧ Coherent L ((directLimit σ η M n).gr q) :=
  ⟨z.stable_coherent.stages _ (a.leray_second b z m u p s t) q,
    z.stable_coherent.grades _ (a.leray_second b z m u p s t) q⟩

theorem leray_grauert [T2Space X] (p : IsProperMap (f ≫ k))
    (t : Coherent R M) (n : ℕ) :
    Coherent L (((direct (Ringed.compose σ η)).rightDerived n).obj M) :=
  z.stable_coherent.of_iso (directLimit σ η M n).terminal.symm
    (a.leray_filtration b z m u (properSupport_of_proper p M)
      (fun _ _ _ _ _ h => disjoint_nhds_nhds.mpr h) t n _).1
end Oka.Grauert.Ringed.IsComplexSpace
