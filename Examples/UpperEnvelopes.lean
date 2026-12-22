import ANNS.ChapterIII.UpperEnvelopes

open ANNS.ChapterIII ComplexGeometry Plurisubharmonic Plurisubharmonic.Envelope

example {X : Type} [TopologicalSpace X] {A : Atlas X} {U : Set X}
    {ι : Type*} [Nonempty ι] {G : ι → X → WithBot ℝ}
    (ho : IsOpen U) (hb : LocallyBounded U G) (hg : ∀ i,A.PshOn (G i) U) :
    A.PshOn (envelope G) U := Atlas.proposition_2_86 ho hb hg

example {X : Type} [TopologicalSpace X] {A : Atlas X} {U : Set X}
    {ι : Type*} [Nonempty ι] {G : ι → X → WithBot ℝ}
    (ho : IsOpen U) (hb : LocallyBounded U G) (hg : ∀ i,A.PshOn (G i) U)
    {h : X → WithBot ℝ} (hp : A.PshOn h U) (hm : ∀ i, ∀ x ∈ U,G i x ≤ h x) :
    ∀ x ∈ U,envelope G x ≤ h x :=
  (Atlas.least_envelope ho hb hg).2.2 h hp hm
