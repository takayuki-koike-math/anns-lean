import ANNS.ChapterIII.NaturalTowerCounterexample

section Example0
open CategoryTheory AlgebraicGeometry Set
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution
open Modification Cartier Cartier.Pullback PointBlowup IsLocalRing StrictBlowup ANNS.ChapterIII.Coherence
open scoped ENat
set_option autoImplicit false
noncomputable section
variable {R T : LocRingSpC} {x : R.space} {π : T ⟶ R} {y : T.space} {n : ℕ}
variable {S L : LocRingSpC} {I : DefiningIdeal R} 


open TopologicalSpace Filter
open NaturalTower Reduction Monomial.Separation
variable {A B C Z K : Set R.space} {W Y : Set T.space} {P : Set S.space} {m k : ℕ}
variable {ρ : S ⟶ T} {f : S ⟶ R} {g : L ⟶ S} {q : S.space} {o : L.space}

open NaturalTower.Sheets ANNS.ChapterIII.ComplexTangent
open scoped Topology
variable {F G : H 2 → ℂ} {φ : ℂ → ℂ} {z : H 3} {p : H 2} {t : ℂ}

example : ∃ φ : ℂ → ℂ, (∀ x, AnalyticAt ℂ φ x) ∧ φ 0 ≠ 0 ∧
    ∀ j, ∃ c, c ≠ 0 ∧ HighZero φ c j := Sheets.entire_exists

example : ∃ R : LocRingSpC, IsComplexSpace R ∧ Reduced R ∧
    ¬ ∃ (T : LocRingSpC) (π : T ⟶ R), IsComplexManifold T ∧
        Nonempty (Tower π (singular R)) := by
  obtain ⟨R,h,r,t⟩ := Sheets.counterexample
  exact ⟨R,h,r,fun ⟨T,π,k,b⟩ => t T π k b⟩

example : ¬ DesingularizationInput := Sheets.not_desingularizationInput

end
end Example0

section Example1
open CategoryTheory AlgebraicGeometry Set
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution
open Modification Cartier Cartier.Pullback PointBlowup IsLocalRing StrictBlowup ANNS.ChapterIII.Coherence
open scoped ENat
set_option autoImplicit false
noncomputable section
variable {R T : LocRingSpC} {x : R.space} {π : T ⟶ R} {y : T.space} {n : ℕ}
variable {S L : LocRingSpC} {I : DefiningIdeal R} 


open TopologicalSpace Filter
open NaturalTower Reduction Monomial.Separation
variable {A B C Z K : Set R.space} {W Y : Set T.space} {P : Set S.space} {m k : ℕ}
variable {ρ : S ⟶ T} {f : S ⟶ R} {g : L ⟶ S} {q : S.space} {o : L.space}

open NaturalTower.Sheets ANNS.ChapterIII.ComplexTangent
open scoped Topology
variable {F G : H 2 → ℂ} {φ : ℂ → ℂ} {z : H 3} {p : H 2} {t : ℂ}

variable {c : ℂ} {O : Opens ℂ} {j : ℕ} {r₀ : ℂ → ℂ}
variable {D : Set (surface φ).space} {u : ∀ x, AnalyticAt ℂ φ x}

example (l : Expansion u D O c (j+1) r₀) :
    Sheets.link O c j ≫ l.morphism = l.lower.morphism := l.commutes

example (l : Expansion u D O c j r₀) :
    l.morphism.val.base ⁻¹' D ⊆ {mark l.center j} := l.avoids

example (l : Expansion u D O c j r₀) (a : φ 0 ≠ 0) (e : c ≠ 0) :
    ∃ B C, Both D l.morphism (mark l.center j) B C := l.two_branches a e

example (a : HighZero φ c j) (u : ∀ x, AnalyticAt ℂ φ x)
    (d : Thin (surface φ) D) : ∃ O r, Expansion u D O c j r := a.expansion u d

end
end Example1

section Example2
open CategoryTheory AlgebraicGeometry Set
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution
open Modification Cartier Cartier.Pullback PointBlowup IsLocalRing StrictBlowup ANNS.ChapterIII.Coherence
open scoped ENat
set_option autoImplicit false
noncomputable section
variable {R T : LocRingSpC} {x : R.space} {π : T ⟶ R} {y : T.space} {n : ℕ}
variable {S L : LocRingSpC} {I : DefiningIdeal R} 


open TopologicalSpace Filter
open NaturalTower Reduction Monomial.Separation
variable {A B C Z K : Set R.space} {W Y : Set T.space} {P : Set S.space} {m k : ℕ}
variable {ρ : S ⟶ T} {f : S ⟶ R} {g : L ⟶ S} {q : S.space} {o : L.space}

open NaturalTower.Sheets ANNS.ChapterIII.ComplexTangent
open scoped Topology
variable {F G : H 2 → ℂ} {φ : ℂ → ℂ} {z : H 3} {p : H 2} {t : ℂ}

variable {c : ℂ} {O : Opens ℂ} {j : ℕ} {s : ℂ}

example : IsComplexSpace (testSpace O c j) ∧ Reduced (testSpace O c j) :=
  ⟨test_complex O c j,test_reduced O c j⟩

example (h : c ∈ O) (hs : s^2 = 1) :
    Tendsto (arc h j hs) (𝓝 c) (𝓝 (mark h j)) := arc_tendsto h j hs

example (h : c ∈ O) : Dense ({mark h j} : Set (testSpace O c j).space)ᶜ :=
  dense_off h j

example (z : (testSpace O c j).space) :
    coords ((Sheets.link O c j).val.base z) = pair (coords z 0) ((coords z 0 - c) * coords z 1) :=
  link_coords z

example (h : c ∈ O) :
    (Sheets.link O c j).val.base (mark h j) = mark h (j+1) := link_mark h j

end
end Example2

section Example3
open CategoryTheory AlgebraicGeometry Set
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution
open Modification Cartier Cartier.Pullback PointBlowup IsLocalRing StrictBlowup ANNS.ChapterIII.Coherence
open scoped ENat
set_option autoImplicit false
noncomputable section
variable {R T : LocRingSpC} {x : R.space} {π : T ⟶ R} {y : T.space} {n : ℕ}
variable {S L : LocRingSpC} {I : DefiningIdeal R} 


open TopologicalSpace Filter
open NaturalTower Reduction Monomial.Separation
variable {A B C Z K : Set R.space} {W Y : Set T.space} {P : Set S.space} {m k : ℕ}
variable {ρ : S ⟶ T} {f : S ⟶ R} {g : L ⟶ S} {q : S.space} {o : L.space}

open NaturalTower.Sheets ANNS.ChapterIII.ComplexTangent
open scoped Topology
variable {F G : H 2 → ℂ} {φ : ℂ → ℂ} {z : H 3} {p : H 2} {t : ℂ}

variable {c : ℂ} {O : Opens ℂ} {j : ℕ} {r₀ : ℂ → ℂ}
variable {D : Set (surface φ).space} {u : ∀ x, AnalyticAt ℂ φ x}

example (h : c ∈ O) (j : ℕ) :
    let g := Sheets.link O c j
    let o := mark h j
    Ideal.map (Pullback.sharp g o) (Sheets.maximal (testSpace O c (j+1)) (g.val.base o)) ≤
      Ideal.span {LocalCoordinates.globalGerm (testSpace O c j) o (Sheets.shift O c j c)} :=
  link_maximal h j

example (l : Expansion u D O c (j+1) r₀) (e : c ≠ 0) (d : Thin (surface φ) D) :
    Contact D l.morphism (Sheets.link O c j) (mark l.center j) := l.contact e d

example (l : Expansion u D O c j r₀) (e : c ≠ 0)
    (d : Thin (surface φ) D) (a : φ 0 ≠ 0) : Trial D j l.morphism := l.trial e d a

example (u : ∀ x, AnalyticAt ℂ φ x) (a : φ 0 ≠ 0)
    (h : ∀ j, ∃ c, c ≠ 0 ∧ HighZero φ c j)
    (π : T ⟶ surface φ) (g : IsComplexManifold T) :
    ¬ Nonempty (Tower π (singular (surface φ))) := Sheets.obstruction u a h π g

example (u : ∀ x, AnalyticAt ℂ φ x) (a : φ 0 ≠ 0)
    (h : ∀ j, ∃ c, c ≠ 0 ∧ HighZero φ c j) : ¬ DesingularizationInput :=
  Sheets.no_input u a h

end
end Example3
