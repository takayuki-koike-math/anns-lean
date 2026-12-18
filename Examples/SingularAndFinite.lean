import ANNS.ChapterIII.SingularAndFinite

noncomputable section

open CategoryTheory TopologicalSpace Set
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterII.SheafModules
open ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open ANNS.ChapterIII.Coherence ANNS.ChapterIII.ComplexTangent
open Dimension LocalCoordinates
open scoped Classical

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (R T : LocRingSpC) (h : IsComplexSpace R) (kT : IsComplexSpace T)

include h in
example : AnalyticSubset R (Reduction.singular R) := (theorem_2_52 h).2.1

include h in
example : Reduction.singular R =
    (Reduction.topology R).symm ⁻¹' Reduction.singular (Reduction.object R) ∪
      SingularLocus.nilSupport R := SingularLocus.decomposition h

example {n m d : ℕ} {D : Opens (H n)} {W : Opens D}
    (s : Fin m → Sections (model D).space W)
    (J : DefiningIdeal (model D)) (q : J.base) (hf : J.FiniteAt q.val) (hq : q.val ∈ W)
    (hs : J.atPoint q.val = generatedAt (R := model D) s hq)
    (hd : localDim J.object q = d) :
    NonSingularAt J.object q ↔ (Jacobian.matrix s q.val).rank = n - d :=
  Jacobian.formula_163 s J q hf hq hs hd

example : Reduction.singular Fermat.space = ∅ := Fermat.example_2_53.2.2.2

variable (f : R ⟶ T)
include h kT

example (hf : Atlas.Ramification.FiniteMap f) (x : R.space) :
    localDim R x ≤ localDim T (f.val.base x) := FiniteDimension.pointwise f h kT hf x

example (hf : Atlas.Ramification.FiniteMap f) (hs : Function.Surjective f.val.base)
    (y : T.space) :
    IsGreatest (localDim R '' (f.val.base ⁻¹' {y})) (localDim T y) :=
  FiniteDimension.maximum f h kT hf hs y

example (hf : Atlas.Ramification.FiniteMap f) (hs : Function.Surjective f.val.base) :
    dim R = dim T := (FiniteDimension.lemma_2_54 f h kT hf).2 hs

example (hf : IsProperMap f.val.base) {M : SheafOfModules.{0} (structureSheaf R)}
    (hm : Coherent M) (q : ℕ) :
    Coherent (((Modules.direct (ThickModel.ringed f)).rightDerived q).obj M) :=
  theorem_2_169 f h kT hf hm q
