import ANNS.ChapterIII.NemirovskiBoundaryTheorem

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
open CategoryTheory TopologicalSpace ANNS.ChapterIII ANNS.ChapterIII.Nemirovski
open scoped Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5500
open ComplexTangent ComplexGeometry Filter Set Function
open scoped Topology ContDiff Manifold ComplexOrder ComplexConjugate
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ComplexGeometry.AnalyticGeometry Plurisubharmonic Plurisubharmonic.Strict
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {x y : X} {n : ℕ}
variable {ψ f : X → ℝ} {U W : Opens X} {V M : Set X} {b : A.Pure n}

example (b : A.Pure n) (x : U) :
    (A.openAtlas U).RealCAt ∞ ((U : Set X).domRestrict ψ) x ↔ A.RealCAt ∞ ψ x.val :=
  real_open b x

example (r : RegularPoint A ψ x) (h : A.RealCAt ∞ ψ x) :
    ∀ᶠ y in 𝓝 x, RegularPoint A ψ y := r.near h

variable [T2Space X] [SecondCountableTopology X] (b : A.Pure 2)
    (s : SteinSpace (A.object.restrict U)) (ne : (frontier (U : Set X)).Nonempty)
    (k : IsCompact (frontier (U : Set X))) (l : LeviLeaf.Flat A (frontier (U : Set X)))

include b s in
example : ∃ f : X → ℝ, A.RealCOn ∞ f U ∧ A.StrictPshOn (Plane.ofReal f) U :=
  ambient_strict b s

include b s ne k l in
example (i : frontier (U : Set X) ⊆ W) (g : W → ℝ)
    (d : (A.openAtlas W).RealCOn ∞ g univ)
    (p : (A.openAtlas W).PshOn (Plane.ofReal g) univ)
    (a : ∀ x : W, x.val ∈ U ↔ g x < 0)
    (z : ∀ x : W, x.val ∈ frontier (U : Set X) ↔ g x = 0)
    (r : ∀ x : W, x.val ∈ frontier (U : Set X) → RegularPoint (A.openAtlas W) g x) :
    False := on_neighborhood b s ne k l i ⟨g,d,p,a,z,r⟩

include b s ne k l in
example (o : IsOpen V) (i : frontier (U : Set X) ⊆ V) (h : A.RealCOn ∞ ψ V)
    (p : A.PshOn (Plane.ofReal ψ) V) (a : ∀ x ∈ V, x ∈ U ↔ ψ x < 0)
    (z : ∀ x ∈ V, x ∈ frontier (U : Set X) ↔ ψ x = 0) :
    ∃ x ∈ frontier (U : Set X), ¬ RegularPoint A ψ x := by
  by_contra! r
  exact theorem_2_191 b s ne k l ⟨V,ψ,o,i,h,p,a,z,r⟩
