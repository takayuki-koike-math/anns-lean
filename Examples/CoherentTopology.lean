import ANNS.ChapterIII.CoherentTopology

/- III.2.166. These are the original ANNS sections, restriction and module morphism. -/
noncomputable section
open CategoryTheory TopologicalSpace Opposite
open scoped Classical Oka.Grauert.Cut.Charts ANNS.ChapterIII.SectionTopology
open ANNS.ChapterIII ANNS.ChapterIII.Coherence ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CoherentSections

variable {R : LocRingSpC} (h : IsComplexSpace R)
variable {U V : Opens R.space} {M N : SheafOfModules.{0} (structureSheaf R)}
variable (m : Coherent M) (n : Coherent N)

example :
    let _ := CoherentSections.complex M U
    let _ := metric h m U
    CompleteSpace (Sec M U) ∧ ContinuousSMul ℂ (Sec M U) ∧ PolynormableSpace ℂ (Sec M U) :=
  ⟨(frechet h m U).2.1,(frechet h m U).2.2.2.2.1,(frechet h m U).2.2.2.2.2.2⟩

example (P : LocalModel h M U) :
    @Topology.IsQuotientMap P.E (Sec M U) _ (topology h m U)
      (fun x ↦ P.project x) := quotient h m P

example (v : M ⟶ N) :
    let _ := topology h m U
    let _ := topology h n U
    Continuous (fun s : Sec M U ↦ (v.val.app (op U)).hom s) :=
  continuous_morphism h m n v U

example (i : V ≤ U) (c : IsCompact (closure (V : Set R.space)))
    (k : closure (V : Set R.space) ⊆ U) :
    let _ := topology h m U
    let _ := topology h m V
    Continuous (Oka.Transfer.rst M i) ∧ IsCompactOperator (Oka.Transfer.rst M i) :=
  ⟨continuous_restriction h m i,compact_restriction h m i c k⟩

end

/- III.2.173 and III.2.122. Use the actual map on Chapter II cohomology.
   The target family may have proper union. -/
noncomputable section
open CategoryTheory TopologicalSpace
open scoped Classical
open ANNS.ChapterIII ANNS.ChapterIII.Coherence ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CoherentCech
open ANNS.ChapterII.OrderedCech

variable {R : LocRingSpC} (h : IsComplexSpace R)
variable {ι : Type} [Finite ι] {U W : ι → Opens R.space}
variable {M : SheafOfModules.{0} (structureSheaf R)} (m : Coherent M)
variable (c : ∀ j, IsCompact (closure (W j : Set R.space)))
variable (k : ∀ j, closure (W j : Set R.space) ⊆ U j)

include c in
example (q : ℕ) (s : Function.Surjective (onH ((SheafOfModules.toSheaf
    (structureSheaf R)).obj M).obj (subfamily k) q)) :
    let _ := topology h m W q
    let _ := scalars h m W q
    FiniteDimensional ℂ (Classes h m W q) ∧ T2Space (Classes h m W q) :=
  same_index h m c k q s

include c in
example (l : Modules.FiniteLocallyFree (X := R.space.toRingedSpace) M)
    (s : Function.Surjective (onH (sheaf M).obj (subfamily k) 0)) :
    let d := coherent_of_finite_locally_free (S := R.space.toRingedSpace) h.coherent l
    let _ := topology h d W 0
    let _ := scalars h d W 0
    FiniteDimensional ℂ (Classes h d W 0) ∧ T2Space (Classes h d W 0) :=
  locally_free h l c k 0 s

end

/- III.2.174 and III.2.121(i). Compare II.3.79 and II.3.61 on the actual quotient. -/
noncomputable section
open CategoryTheory TopologicalSpace
open scoped Classical
open ANNS.ChapterIII ANNS.ChapterIII.Coherence ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CoherentCech
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison

variable {R : LocRingSpC} (h : IsComplexSpace R) [CompactSpace R.space]
variable {ι : Type} [Finite ι] {U : ι → Opens R.space}
variable {M : SheafOfModules.{0} (structureSheaf R)} (m : Coherent M)

include h m in
example : ∃ (I : Type) (_ : Finite I) (V : I → Opens R.space), Leray (sheaf M) V :=
  finite_leray h m

example (u : Leray (sheaf M) U) (q : ℕ) :
    let _ := cycleTopology h m U q
    let _ := CartanSerre.topology M q
    Topology.IsQuotientMap (fun x : Cycles h m U q ↦ derived h m u q (classOfCycle h m U q x)) :=
  (quotient h m u q).2

include h in
example (l : Modules.FiniteLocallyFree (X := R.space.toRingedSpace) M) (q : ℕ) :
    let _ := CartanSerre.scalarModule M R.scalar q
    let _ := CartanSerre.topology M q
    FiniteDimensional ℂ ((sheafCohomology (TopCat.of R.space) (structureSheaf R) ⊤ q).obj M) ∧
      T2Space ((sheafCohomology (TopCat.of R.space) (structureSheaf R) ⊤ q).obj M) :=
  locally_free_finite h l q

end
