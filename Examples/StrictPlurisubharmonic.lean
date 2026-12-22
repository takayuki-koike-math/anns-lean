import ANNS.ChapterIII.StrictPlurisubharmonic

open ANNS.ChapterIII ComplexTangent ComplexGeometry Plurisubharmonic
open Plurisubharmonic.Strict Set Filter
open scoped Topology ContDiff ComplexOrder

example {n : ℕ} {U : Set (H n)} {f : H n → ℝ}
    (hu : IsOpen U) (hf : ContDiffOn ℝ 2 f U)
    (hp : ∀ x ∈ U,(Strict.matrix f x).PosDef) :
    StrictOn U (Plane.ofReal f) := (strict_iff hu hf).mpr hp

example {X : Type} [TopologicalSpace X] [T2Space X] {A : Atlas X} {u : X → WithBot ℝ}
    (h : A.StrictPshOn u univ) {ψ : X → ℝ} (hs : A.RealCOn ∞ ψ univ)
    (hc : HasCompactSupport ψ) :
    ∀ᶠ t in 𝓝 (0 : ℝ), A.PshOn (Atlas.perturb u ψ t) univ :=
  (Atlas.strict_perturb_iff isOpen_univ).mp h ψ hs hc (subset_univ _)

example {n : ℕ} :
    StrictOn (univ : Set (H n))
      (Plane.ofReal (fun z ↦ Real.log (1 + ∑ i, Real.exp (z i).re))) :=
  Chain.strict_potential
