import ANNS.ChapterIII.CompactSerreDuality

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory ANNS.ChapterIII ANNS.ChapterII ANNS.ChapterII.Ringed
open ComplexGeometry HolBundle Presentation Hodge Dolbeault FormTopology
open ANNS.NonnegativeCohomology

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {A : Atlas X} {n r p q l : ℕ} (b : A.Pure n) (E : Object A r)
    {M : Serre.Coefficients A} (e : M ≅ E.sheaf)

-- Neither a choice of global rank nor a choice of metric is required.
example (h : Modules.FiniteLocallyFree M) :
    FiniteDimensional ℂ (Serre.Group A M q) ∧ T2Space (Serre.Group A M q) :=
  Serre.lemma_2_121_i h q

example (h : Modules.FiniteLocallyFree M) (hq : q ≤ n) :
    Serre.Group A M q ≃L[ℂ] StrongDual ℂ (Serre.Group A (Serre.twist b M) (n-q)) :=
  Serre.duality h b q hq

example (h : Modules.FiniteLocallyFree M) (hq : q ≤ n)
    (x : Serre.Group A M q) (y : Serre.Group A (Serre.twist b M) (n-q)) :
    let _ := (Serre.ranks_finite h).fintype
    Serre.duality h b q hq x y =
      ∑ i, Serre.onLocus h b i q hq
        (Serre.splitGroup h M q x i) (Serre.splitTwisted h b (n-q) y i) :=
  Serre.duality_apply h b hq x y

example (h : Modules.Rank M r) (hq : q ≤ n) :
    Serre.Group A M q ≃L[ℂ] StrongDual ℂ (Serre.Group A (Serre.twist b M) (n-q)) :=
  Serre.forRank b h q hq

example (hq : q ≤ n) :
    Serre.Group A E.sheaf q ≃L[ℂ] StrongDual ℂ (Serre.Group A (Serre.twist b E.sheaf) (n-q)) :=
  Serre.forRank b E.rank q hq

example : Serre.twist b M ≅ Tangent.omegaWith b n (Dual.bundle E.data) :=
  Serre.twistSheaf b e

variable (g G : Fundamental.Metric b)

example (hq : q+l = n) : Serre.induced e g hq = Serre.induced e G hq :=
  Serre.induced_metric e g G hq

example (hq : q+l = n) (u : cycles (E.data.dbar ⊤ 0) q)
    (w : cycles ((Dual.bundle E.data).data.dbar ⊤ n) l) :
    Serre.induced e g hq
      (Serre.ordinary b e q (classOf _ (fun _ z ↦ E.data.dbar_square z) q u))
      (Serre.twisted b e l (classOf _ (fun _ z ↦ (Dual.bundle E.data).data.dbar_square z) l w)) =
      Serre.integral (E := E) g u.val w.val :=
  Serre.induced_class e g hq u w

example (C : Cover E.data) : C.topDol 0 q ≃L[ℂ] Serre.Group A M q :=
  Serre.topComparison b (E := E) (F := E) E.data.functionEncoding e C q

variable [MeasurableSpace X] [BorelSpace X]

example (hp : p ≤ n) (hq : q ≤ n) :
    Dol E.data p q ≃ₗ[ℂ] Module.Dual ℂ (Dol (Dual.bundle E.data).data (n-p) (n-q)) :=
  (Partners.evaluation E.data).dolIso g (Nat.add_sub_of_le hp) (Nat.add_sub_of_le hq)

example (h : E.data.Metric) (u v : E.data.Form ⊤ p q) :
    (Partners.evaluation E.data).integrate g ((Partners.evaluation E.data).beta g h ⊤ p q u) v =
      l2 g h (E.data.asMixed ⊤ p q v) (E.data.asMixed ⊤ p q u) :=
  (Partners.evaluation E.data).integrate_beta g h u v

example (h : Modules.FiniteLocallyFree M) (i : Serre.ranks h) (hq : q ≤ n) :
    Serre.Group (A.openAtlas (Serre.locus h i)) (Serre.restrict h i) q ≃L[ℂ]
      StrongDual ℂ (Serre.Group (A.openAtlas (Serre.locus h i))
        (Serre.twist (Atlas.open_pure b (Serre.locus h i)) (Serre.restrict h i)) (n-q)) :=
  Serre.onLocus h b i q hq
