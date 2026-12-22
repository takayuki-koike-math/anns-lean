import ANNS.ChapterIII.SteinVanishing

/- III.2.155–156 with II.3.61 and the ordered Čech comparison. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Set
open scoped Classical
open ANNS.ChapterIII ANNS.ChapterIII.Coherence ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open ANNS.ChapterIII.Bumping.Support
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open Exhaustion Contraction
variable {R : LocRingSpC} (h : IsComplexSpace R) (r : IsComplexManifold R)
variable {M : SheafOfModules.{0} (structureSheaf R)}

include r in
example (a : StronglyOneComplete h) (m : Coherent M) (q : ℕ) (k : 0 < q) :
    IsZero ((sheafCohomology (TopCat.of R.space) (structureSheaf R) ⊤ q).obj M) :=
  (Bump.complete_cartan h r a m).2 q k

include r in
example (a : StronglyOneComplete h)
    (m : Modules.FiniteLocallyFree (X := R.space.toRingedSpace) M) :
    Cartan.PositiveVanishing M :=
  Bump.complete_locally_free h r a m

include r in
example (m : Coherent M) {ι : Type} {B : ι → Opens R.space}
    (s : ∀ i, StronglyOneComplete (open_complex h (B i))) (e : iSup B = ⊤) :
    Leray (CoherentCech.sheaf M) B :=
  Bump.complete_leray h r m s e

include h r in
example : ∃ (J : Type) (_ : Countable J) (B : J → Opens R.space),
    iSup B = ⊤ ∧ LocallyFinite (fun j => (B j : Set R.space)) ∧
    (∀ j, IsCompact (closure (B j : Set R.space))) ∧
    ∀ M : SheafOfModules.{0} (structureSheaf R), Coherent M → Leray (CoherentCech.sheaf M) B := by
  obtain ⟨J,c,b,e,f,l,_,_,t⟩ := Bump.ball_cover h r
  exact ⟨J,c,fun j => (b j).dom,e,f,fun j => (l j).1,t⟩

example (m : Coherent M) {ι : Type} (b : ι → Region (ThickModel.functions h))
    (e : (⨆ i, (b i).dom) = ⊤) : Leray (CoherentCech.sheaf M) (fun i => (b i).dom) :=
  Bump.balls_leray h m b e

end

/- III.2.157 and 165 for arbitrary complex spaces, including nilpotents. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Set
open scoped Classical
open ANNS.ChapterIII ANNS.ChapterIII.Coherence ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open ANNS.ChapterIII.Bumping.Support
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open Exhaustion Contraction
variable {R : LocRingSpC} (h : IsComplexSpace R)
variable {M : SheafOfModules.{0} (structureSheaf R)}

example : SteinSpace R ↔ StronglyOneComplete h := Exhaustion.stein_iff h

include h in
example {v : R.space → ℝ} (k : Continuous v) (e : Exhausts v)
    (s : Plurisubharmonic.Space.CkStrictOn (Potentials.base h) 2 v univ) :
    SteinSpace R :=
  stein_of_strict h k e s

example (s : StronglyOneComplete h) (m : Coherent M) : Cartan.GlobalGeneration M :=
  (cartan_of_complete h s m).1

example (s : StronglyOneComplete h) (m : Coherent M) : Cartan.CompactGeneration M :=
  cartan_compact_of_complete h s m

example (s : StronglyOneComplete h) (m : Coherent M) (q : ℕ) (k : 0 < q) :
    IsZero ((sheafCohomology (TopCat.of R.space) (structureSheaf R) ⊤ q).obj M) :=
  (cartan_of_complete h s m).2 q k

example (m : Coherent M) {ι : Type} {B : ι → Opens R.space}
    (s : ∀ i, StronglyOneComplete (open_complex h (B i))) (e : iSup B = ⊤) :
    Leray (CoherentCech.sheaf M) B :=
  leray_of_complete h m s e

end

noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Set
open scoped Classical
open ANNS.ChapterIII ANNS.ChapterIII.Coherence ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open ANNS.ChapterIII.QConvexity ANNS.ChapterIII.QConvexity.RealModel
open Exhaustion

variable {R : LocRingSpC} [ConnectedSpace R.space] [NoncompactSpace R.space]
    (m : IsComplexManifold R) {n : ℕ}

example (d : m.chart.atlas.Pure n) (p : 1 ≤ n) :
    QComplete (example_2_31_i m) .strong n := strong_n m d p

example (d : m.chart.atlas.Pure 1) :
    StronglyOneComplete (example_2_31_i m) :=
  (strong_one_complete (example_2_31_i m)).mp (open_surface m d)

example (d : m.chart.atlas.Pure 1) : SteinSpace R := surface_stein m d

example (d : m.chart.atlas.Pure 1) {M : SheafOfModules.{0} (structureSheaf R)}
    (l : Coherent M) : Cartan.GlobalGeneration M ∧ Cartan.PositiveVanishing M :=
  surface_cartan m d l

end

noncomputable section
open Set TopologicalSpace ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open ANNS.ChapterIII.GrauertTorus ANNS.ChapterIII.QConvexity
open scoped Classical

variable {a b θ : ℝ}

example {z : H 2} (h : (z 0).re ∈ Ioo 0 1) :
    potential 0 1 (πθ θ z) =
      -Real.log (Real.sin (Real.pi * (z 0).re) ^ 2) := by
  simpa using formula θ (show (1:ℝ) ≤ 0+1 by simp) (z:=z) h

example (p : a < b) (j : b ≤ a+1) :
    Exhaustion.Exhausts (rho a b) := compact_closure p j

example (i : Irrational θ) :
    QComplete (example_2_31_i (manifold θ 0 1)) .weak 1 ∧
      ¬ HolomorphicallyConvex (space θ 0 1) ∧ ¬ SteinSpace (space θ 0 1) ∧
      ¬ QComplete (example_2_31_i (manifold θ 0 1)) .strong 1 :=
  GrauertTorus.complement i

example (i : Irrational θ) (l : 0 < a) (p : a < b) (r : b < 1) :
    QComplete (example_2_31_i (manifold θ a b)) .weak 1 ∧
      ¬ HolomorphicallyConvex (space θ a b) ∧ ¬ SteinSpace (space θ a b) ∧
      ¬ QComplete (example_2_31_i (manifold θ a b)) .strong 1 :=
  counterexample i p (by linarith)

end

noncomputable section
open TopologicalSpace ANNS.ChapterIII ANNS.ChapterII.Ringed
open ComplexGeometry ComplexGeometry.AnalyticGeometry QConvexity
open HolBundle HolBundle.Presentation HolBundle.Presentation.Dolbeault CompleteDolbeault

variable {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
   {A : Atlas X} {n r : ℕ} (b : A.Pure n) (h : QComplete (example_2_31_i A.manifold) .strong 1)

include b h in
example (E : Object A r) (p q : ℕ) : Subsingleton (Dol E.data p (q+1)) :=
  theorem_2_155_forms b h E p q

include b h in
example (E : Object A r) (p q : ℕ) : Subsingleton (DolK E.data p (q+1)) :=
  theorem_2_155_currents b h E p q

include b h in
example (E : Object A r) {p q : ℕ} (v : E.data.Form ⊤ p (q+1))
    (hv : E.data.dbar ⊤ p (q+1) v = 0) : ∃ u, E.data.dbar ⊤ p q u = v :=
  CompleteDolbeault.solve b h E v hv

end
