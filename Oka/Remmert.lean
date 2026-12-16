module

public import Oka.ImageAnnihilator
public import Oka.GrauertManifold

/-! Remmert’s proper mapping theorem, including the direct image of any closed analytic subset. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein AnalyticSheaf Transfer
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y} {f : TopCat.of X ⟶ TopCat.of Y}
variable {E : Set X}



theorem analytic_univ (A : Functions X) : AnalyticSubset A univ :=
  fun _ => ⟨⊤,trivial,0,Fin.elim0,fun _ => ⟨fun _ i => Fin.elim0 i,fun _ => trivial⟩⟩

variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]

variable (g : Map A B f) (a : Atlas A) (b : Atlas B) (hf : IsProperMap f)
include g a b hf

/-- The ideal of the image consists of all functions whose pullback vanishes
on the given analytic subset. Grauert in degree zero makes it coherent. -/
theorem image_ideal_coherent (h : AnalyticSubset A E) :
    Coherent B.R (B.vanishingIdeal (f '' E)) := by
  apply coherent_of_mono B.R (B.ideal (f '' E)).ι _ b.coherent
  apply Remmert.ideal_finite_of_push g
  exact coherent_via_iso (zeroth g.ringMap _).symm
    (proper_coherent g a b hf (Remmert.quotient_coherent a h) 0)

/-- Remmert's proper mapping theorem for reduced spaces. -/
theorem remmert (h : AnalyticSubset A E) : AnalyticSubset B (f '' E) :=
  Remmert.analytic_of_finite (hf.isClosedMap E h.closed)
    (image_ideal_coherent g a b hf h).1

theorem remmert_range : AnalyticSubset B (range f) := by
  simpa only [image_univ] using remmert g a b hf (analytic_univ A)

omit g a b hf in
theorem remmert_local (v : Map A B f) (e : LocalEmbeddings A) (d : LocalEmbeddings B)
    (h : IsProperMap f) (k : AnalyticSubset A E) : AnalyticSubset B (f '' E) :=
  remmert v e.atlas d.atlas h k

variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)} {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {T : Thickening R A} {D : Thickening S B}

omit g in
/-- Analyticity of the underlying set on the reductions, also in the
presence of nilpotents. This does not prescribe a scheme structure on the image. -/
theorem remmert_thickening {v : Map A B f} (_u : Layers.Lift T D v)
    (h : AnalyticSubset A E) : AnalyticSubset B (f '' E) :=
  remmert v a b hf h

end Oka.Grauert
