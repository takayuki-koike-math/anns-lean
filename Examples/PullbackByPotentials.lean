import ANNS.ChapterIII.PullbackByPotentials

open ANNS.ChapterIII ComplexGeometry ComplexTangent TopologicalSpace
open Atlas.Potential

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {A : Atlas X} {B : Atlas Y} {C : Atlas Z} {F : X → Y} {G : Y → Z}

example (hF : A.Regular B F) (P : Data B) :
    (∃! R : Global A,Pull F P.toGlobal R) ↔
      ∀ x : X,x ∈ closure {z | P.function (F x) (F z) ≠ ⊥} :=
  (remark_2_100 hF P).trans (centers_iff hF P)

example {T : Global C} {R : Global B} {S : Global A}
    (hg : Pull G T R) (hf : Pull F R S) : Pull (G ∘ F) T S :=
  hg.comp hf

example {D : Set X} (h : IsSubmanifold A D) (P : Data A) :
    (∃! T : Global h.atlas,Pull (Subtype.val : D → X) P.toGlobal T) ↔
      Admissible (Subtype.val : D → X) P :=
  restriction h P

open Plurisubharmonic.PotentialCurrent

example {n : ℕ} {U : Opens (H n)} {u v : H n → WithBot ℝ}
    (hu : Potential U u) (hv : Potential U v) :
    current U u = current U v ↔ Shift U u v := current_eq hu hv


section Singular

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed AnalyticGeometry
open AnalyticGeometry.Integration AnalyticGeometry.Integration.Source
open AnalyticGeometry.Integration.Restriction Plurisubharmonic

variable {R : LocRingSpC} {A : Set R.space} {n p : ℕ}
    {h : IsComplexManifold R} {a : h.chart.atlas.Pure n}
    {s : Source R A} {b : s.smooth.chart.atlas.Pure p}

example (t : Source R A) (c : t.smooth.chart.atlas.Pure p)
    {q : R.space} {U : Opens (H n)} {u : H n → WithBot ℝ}
    (hu : Psh U u) (hi : s.IntegrableAlong h a b q U u) (y : t.domain.space) :
    Atlas.NontrivialComponents (t.parameterDomain h a c q y U) (u ∘ t.viewC h a c y q) :=
  (integrableAlong_iff_components hu).mp (t.mass_transfer h a c q s b hi) y

example {C : Centers h a} {K : CompactExhaustion R.space}
    {T₀ : StrongDual ℂ (Source.Test h a C K (p*2))}
    (ht : IsIntegral h a C K A p T₀) (hp : 0 < p)
    (P : Data h.chart.atlas) (ha : AdmissibleAlong h a A p P.toGlobal) :
    ∃ M : ∀ x,WedgePatch h a C K T₀ P x, ∀ x y,CompatiblePatches (M x) (M y) := by
  obtain ⟨M,_,hm⟩ := restriction_2_100 ht hp ha rfl
  exact ⟨M,fun x y ↦ hm P rfl x y (M y)⟩

example : IsConnected (Node.J.support : Set (H 2)) ∧
    ¬ ∃ S : Bidegree.Field (Bidegree.Current Axes.line) 1,
      PotentialCurrent.Pull (Axes.embed 1) (PotentialCurrent.current Axes.plane (Axes.logCoord 0)) S :=
  ⟨Axes.connected,Axes.no_pull zero_ne_one⟩

end Singular
