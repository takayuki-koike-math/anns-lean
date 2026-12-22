import ANNS.ChapterIII.IntegralIntersectionNumbers

open CategoryTheory ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open HolBundle HolBundle.Presentation AnalyticGeometry ChernProduct IntersectionCup
open scoped Simplicial Classical

variable {M : TopCat.{0}} [T2Space M] [CompactSpace M] {A : Atlas M}
    {n : ℕ} (b : A.Pure n) (ht : Triangulable A (2*n))

example (L : Fin n → Picard.Classes A.object) (i : Fin n)
    (u v : Picard.Classes A.object) :
    pairing b ht (Function.update L i (u+v)) =
      pairing b ht (Function.update L i u) + pairing b ht (Function.update L i v) :=
  (pairing b ht).map_update_add L i u v

example (L : Fin n → Picard.Classes A.object) (σ : Equiv.Perm (Fin n)) :
    pairing b ht (L ∘ σ) = pairing b ht L :=
  pairing_perm b ht L σ

example (L : Fin n → Picard.Classes A.object) :
    ∃ (Y : SSet.{0}) (N : ℕ) (R : OrientedCells A (2*n) Y (Fin N)),
      pairing b ht L = R.fundamentalValue (ordinaryProduct (singularC1 A ∘ L)) :=
  pairing_ordinary b ht L

variable [MeasurableSpace M] [BorelSpace M]

example (G : Fundamental.Metric b) (f : Fin n → Factor A) :
    Hodge.integral G (ChernProduct.product (List.ofFn f)) =
      (pairing b ht (fun i => Line.cl (f i).obj) : ℂ) :=
  (pairing_curvature ht G f).symm

example {a : A.Pure 2} (ht : Triangulable A 4) (G : Fundamental.Metric a) (v w : Factor A) :
    (pairing a ht ![Line.cl v.obj,Line.cl w.obj] : ℂ) = intersection G v.metric w.metric :=
  pairing_surface G ht v w

open ChernData

example (G : Fundamental.Metric b) (f : Fin n → Factor A) {Y : SSet.{0}}
    {T : Type} [Fintype T] (R : OrientedCells A (2*n) Y T)
    {E : ∀ k,ChernData (f k)} {l : Y _⦋0⦌ → Indices E}
    (d : R.D.Small (commonOpen E) l) (he : ∀ k,(E k).Represents) :
    topNumber G f =
      (R.fundamentalValue (ordinaryProduct fun i => ordinaryC1 (IntersectionCup.space A) (f i).obj) : ℂ) :=
  formula_203_ordinary G (IntersectionCup.space A) f R d he
