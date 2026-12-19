import ANNS.ChapterIII.DolbeaultHodge

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 210000

noncomputable section

open CategoryTheory CategoryTheory.Limits ANNS.ChapterIII ANNS.ChapterII
open ComplexGeometry HolBundle Presentation Hodge Dolbeault FormTopology
open AnalyticGeometry AnalyticGeometry.CartanSerre Oka.Transfer Oka.Grauert.Serre

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  {A : Atlas X} {r n : ℕ} (E : Object A r)
  {b : A.Pure n} (g : Fundamental.Metric b) (h : E.data.Metric) (p q : ℕ)

example : FiniteDimensional ℂ (harmonic g h p q) :=
  finite_harmonic g h p q

example (u : E.data.Form ⊤ p q) :
    ∃ v : harmonic g h p q, ∃ a w, u = v.val + previous E.data p q a + dagger g h p q w :=
  decompose g h p q u

example (z : Dol E.data p q) : ∃! v, harmonicToClass g h p q v = z :=
  unique_harmonic g h p q z

example : harmonic g h p q ≃ₗ[ℂ] Dol E.data p q := harmonicIso g h p q

example {s : ℕ} (F : Object A s) (e : E.data.Encoding F.data p) :
    let _ := scalarModule F.data.sheaf A.object.scalar q
    harmonic g h p q ≃ₗ[ℂ] (Underlying.D _ q).obj F.data.sheaf :=
  harmonicSheaf g h e q

example : coexactForms g h p n = ⊥ := coexact_top g h p

variable [MeasurableSpace X] [BorelSpace X]

example : Orthogonal g h p q (exactForms E.data p q) (coexactForms g h p q) :=
  (theorem_2_120 g h p q).2.2.2.2.2.1

example (D : Cover E.data) : FrechetHodge.Regular (dolComplex g h D p) :=
  DisplayProbe.LaplaceChart.box_regular g h D p
