import ANNS.ChapterIII.PlurisubharmonicCurrents

open ANNS.ChapterIII ComplexTangent ComplexGeometry Plurisubharmonic
open Plurisubharmonic.Representation MeasureTheory TopologicalSpace

example {n : ℕ} {Ω : Opens (H n)} {f : H n → ℝ} (hn : 1 ≤ n)
    (hf : LocallyIntegrableOn f Ω volume) (ht : semipositiveHessian Ω f hn) :
    ∃ u,RepOn Ω f u := (weak_iff hf).mp ((current_criterion hf hn).mp ht)

example {n m : ℕ} {U : Set (H n)} {V : Set (H m)} {f : H n → WithBot ℝ}
    {F : H m → H n} (hu : IsOpen U) (hv : IsOpen V) (hf : Psh U f)
    (hF : AnalyticOnNhd ℂ F V) (hm : Set.MapsTo F V U) : Psh V (f ∘ F) :=
  proposition_2_83 hf hu hv hF hm

example {X : Type} [TopologicalSpace X] (A : Atlas X) (f : X → ℝ)
    (hp : A.PshOn (Plane.ofReal f) Set.univ) (hm : A.PshOn (Plane.ofReal (-f)) Set.univ) :
    A.PluriharmonicOn (fun x ↦ (f x : ℂ)) Set.univ := (Atlas.lemma_2_84 isOpen_univ).mpr ⟨hp,hm⟩
