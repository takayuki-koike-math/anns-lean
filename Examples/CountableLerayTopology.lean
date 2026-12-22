import ANNS.ChapterIII.CountableLerayTopology

noncomputable section
open TopologicalSpace ANNS.ChapterII.OrderedCech
open ANNS.ChapterIII.ComplexGeometry
open HolBundle HolBundle.Presentation AnalyticGeometry DolbeaultTopology
open scoped Classical
variable {X : Type} [TopologicalSpace X] [T2Space X] [SigmaCompactSpace X]
  {A : Atlas X} {r n : ℕ} (b : A.Pure n) (E : Object A r)
  (D : FormTopology.Cover E.data) (q : ℕ)

-- No hypothesis about separation of the cohomology, or compactness of X.
example (p : ℕ) :
    byForms b (F:=Tangent.valued b p E) (Tangent.omegaEncoding b p E) D q =
      CoherentCech.intrinsic (manifoldSpace b) (Tangent.valued b p E).coherent q :=
  DolbeaultTopology.omega b D q p

variable {ι : Type} [Countable ι] {U : ι → Opens X}

-- With the coefficients O(E), the map is on the original Dolbeault group.
example (u : Leray (DolbeaultTopology.ab E) U) :
    let h := manifoldSpace b
    let _ := CoherentCech.scalars h E.coherent U q
    let _ := CoherentCech.topology h E.coherent U q
    let _ := D.topo 0 q
    CoherentCech.Classes h E.coherent U q ≃L[ℂ] Dolbeault.Dol E.data 0 q :=
  toDolbeault b (E:=E) (F:=E) E.data.functionEncoding D (manifoldSpace b) q u

-- A Hausdorffness test in positive degree.
example (u : Leray (DolbeaultTopology.ab E) U) :
    let _ := CoherentCech.topology (manifoldSpace b) E.coherent U (q+1)
    T2Space (CoherentCech.Classes (manifoldSpace b) E.coherent U (q+1)) ↔
      IsClosed ((D.differential 0 q).range : Set (D.Global 0 (q+1))) :=
  closed_range_iff b (E:=E) (F:=E) E.data.functionEncoding D (manifoldSpace b) q u
