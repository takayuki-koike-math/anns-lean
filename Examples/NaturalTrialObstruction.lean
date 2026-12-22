import ANNS.ChapterIII.NaturalTrialObstruction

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

variable {c : ℂ} {ψ : ℂ → ℂ} {D : Set (surface φ).space} {b : S ⟶ surface φ}
variable (u : ∀ x, AnalyticAt ℂ φ x)

example (e : c ≠ 0) : ∃ ψ, Sheets.Root c ψ := root_exists e

example (r : Sheets.Root c ψ) {z : (surface φ).space} (h : point z 0 = c^2) :
    ∀ᶠ p in 𝓝 z, p ∈ singular (surface φ) → p ∈ face φ ψ ∪ face φ (-ψ) :=
  face_cover u r h

example (a : φ 0 ≠ 0) (e : c ≠ 0) : ¬ ∀ᶠ w in 𝓝 c, Sheets.ν u w = Sheets.ν u (-w) :=
  Sheets.separate u a e

example (l : Arcs u c b q) (a : φ 0 ≠ 0) (e : c ≠ 0)
    (i : ∀ z, b.val.base z ∈ singular (surface φ))
    (v : Dense (b.val.base ⁻¹' D)ᶜ) : ∃ B C, Both D b q B C :=
  l.both a e i v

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

variable {u : S ⟶ T} {X : LocRingSpC} {t : X ⟶ T}

example (c : Contact A f g o) (e : u ≫ π = f)
    (h : W ⊆ π.val.base ⁻¹' A) (y : AnalyticSubset T W)
    (z : (g ≫ u).val.base o ∈ W) :
    ((extendIdeal (g ≫ u) (vanishing T W)).atPoint o).IsPrincipal :=
  c.principal e h y z

example (c : Contact A f g o) (e : u ≫ π = f)
    (h : W ⊆ π.val.base ⁻¹' A) (y : AnalyticSubset T W) (v : IsComplexSpace T) :
    Modules.Invertible (extendIdeal (g ≫ u) (vanishing T W)).asModule :=
  c.invertible e h y v

example (c : Contact A f g o) (e : u ≫ π = f)
    (h : W ⊆ π.val.base ⁻¹' A) (b : Stage t W) :
    ∃ v : L ⟶ X, v ≫ t = g ≫ u :=
  c.lift e h b

example (h : Scattered R A) (x : R.space) :
    maximalIdeal (LocalRing R x) ≤ (vanishing R A).atPoint x := h.maximal x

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

open Atlas
variable (u : ∀ x, AnalyticAt ℂ φ x) {D : Set (surface φ).space}

example : IsProperMap (Sheets.ν u) := Sheets.proper u

example : Set.range (Sheets.ν u) = singular (surface φ) := Sheets.image u

example (d : Thin (surface φ) D) (a : ℂ) :
    ∀ᶠ w in 𝓝[≠] a, Sheets.ν u w ∉ D := Sheets.pull_discrete u d a

example (d : Thin (surface φ) D) : Scattered (surface φ) D := scattered u d

example : Detects (surface φ) (Sheets.ν u '' Metric.closedBall 0 1) := detects u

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

example (u : ∀ x, AnalyticAt ℂ F x) : Smooth (affine 3) (sheet F) :=
  sheet_smooth u

example (u : ∀ x, AnalyticAt ℂ F x) (v : ∀ x, AnalyticAt ℂ G x) (d : F ≠ G)
    (h : z ∈ sheet F) : ¬ ∀ᶠ w in 𝓝 z, w ∈ sheet F → w ∈ sheet G :=
  distinct_germs u v d h

example (u : ∀ x, AnalyticAt ℂ φ x) : IsComplexSpace (surface φ) ∧ Reduced (surface φ) :=
  ⟨surface_complex u,surface_reduced u⟩

example (u : ∀ x, AnalyticAt ℂ φ x) (p : (surface φ).space) :
    p ∈ singular (surface φ) ↔
      point p 2 = 0 ∧ (point p 1)^2 = point p 0 * φ (point p 0)^2 :=
  Sheets.singular_iff u p

end
end Example3

section Example4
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

example (c : Both A (ρ ≫ π) q B C) (v : Over π A) (w : Smooth T W)
    (i : W ⊆ π.val.base ⁻¹' singular R) : ¬ singular R ⊆ A ∪ π.val.base '' W :=
  c.excludes v w i

example (b : Trial A n f) (s : Steps π A n) :
    ∃ (L : LocRingSpC) (v : L ⟶ T) (q : L.space) (B C : Set R.space),
      Both A (v ≫ π) q B C := b.lifts s

example (t : NaturalTower.Unbounded R) (k : Detects R K) (g : IsComplexManifold T) :
    ¬ Nonempty (Tower π (singular R)) := t.no_tower k g

example (t : NaturalTower.Unbounded R) (k : Detects R K) (h : IsComplexSpace R)
    (u : Reduced R) : ¬ DesingularizationInput := t.no_input k h u

end
end Example4

section Example5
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

open scoped Topology

example (h : IsComplexSpace S) (r : Reduced S) {a b : S ⟶ R}
    (e : ∀ z : S.space, a.val.base z = b.val.base z) : a = b := equal_base h r e

example (h : IsComplexSpace S) (r : Reduced S) (f : S ⟶ R)
    (i : ∀ z, f.val.base z ∈ A) : into h r f i ≫ emb R A = f :=
  into_comp h r f i

example (h : IsComplexSpace R) (a : AnalyticSubset R A)
    (g : IsComplexManifold S) (j : S ⟶ R) (p : R ⟶ S)
    (i : ∀ z, j.val.base z ∈ A) (l : Function.LeftInverse p.val.base j.val.base)
    (v : ∀ x ∈ A, j.val.base (p.val.base x) = x) : Smooth R A := smooth_graph h a g j p i l v

example (h : IsComplexSpace R) (a : Smooth R A) (b : Smooth R B)
    (d : ∀ z ∈ A ∩ B, ¬ ∀ᶠ y in 𝓝 z, y ∈ B → y ∈ A)
    (e : ∀ z ∈ A ∩ B, ¬ ∀ᶠ y in 𝓝 z, y ∈ A → y ∈ B)
    (p : (NaturalTower.subspace R (A ∪ B)).space) :
    p ∈ singular (NaturalTower.subspace R (A ∪ B)) ↔ (emb R (A ∪ B)).val.base p ∈ A ∩ B :=
  singular_union h a b d e p

end
end Example5
