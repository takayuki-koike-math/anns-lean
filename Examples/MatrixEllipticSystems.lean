import ANNS.ChapterI.CoupledPhaseLaplacian

/-! A coupled variable principal matrix in arbitrary Euclidean dimension.
This example uses componentwise genuine L2 classes and proves their exact
H2 domain, rather than supplying domain equality as a premise.
-/

noncomputable section
open MeasureTheory TemperedDistribution ANNS
open scoped SchwartzMap

example (l : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
    (u : Fin 2 → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) :
    u ∈ (MatrixPrincipalLaplacian.maximal (CoupledPhaseLaplacian.principal l) 0).domain ↔
      ∀ i,MemSobolev 2 2 (Lp.toTemperedDistributionCLM ℂ volume 2 (u i)) :=
  CoupledPhaseLaplacian.maximal_domain l u

example (A C : ℝ → Matrix (Fin 3) (Fin 3) ℂ) :
    (MatrixPrincipalLaplacian.maximal (F := ℂ) A C).IsClosed :=
  MatrixPrincipalLaplacian.maximal_closed A C

example (A B C : ℝ → Matrix (Fin 3) (Fin 3) ℂ)
    (hA : ∀ i j,(fun x ↦ A x i j).HasTemperateGrowth)
    (hB : ∀ i j,(fun x ↦ B x i j).HasTemperateGrowth)
    (hC : ∀ i j,(fun x ↦ C x i j).HasTemperateGrowth)
    (hBA : ∀ x,B x*A x=1)
    (hb : ∀ i j,MemLp (fun x ↦ B x i j) ⊤ volume)
    (hc : ∀ i j,MemLp (fun x ↦ C x i j) ⊤ volume)
    {u v : Fin 3 → Lp ℂ 2 (volume : Measure ℝ)}
    (hP : (u,v) ∈ (MatrixPrincipalLaplacian.maximal A C).graph) (i : Fin 3) :
    (MatrixPrincipalLaplacian.h2Representative B C hb hc u v i).toDistr=
      Lp.toTemperedDistributionCLM ℂ volume 2 (u i) :=
  MatrixPrincipalLaplacian.h2Representative_distribution A B C hA hB hC hBA hb hc hP i
