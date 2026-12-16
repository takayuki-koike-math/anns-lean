module

public import ANNS.ChapterII.AnnulusBoundaryCharacters
public import ANNS.ChapterII.GoodDegreeClassification
public import ANNS.ChapterII.ConvexGoodBalls

/-! # ANNS II.Ex.2. Comparison with actual singular evaluation on a loop

The proof uses the degree-one comparison of II.3.81 and evaluates the
holomorphic boundary via the Hurewicz map on the same oriented loop.
-/

@[expose] public section
noncomputable section
open ANNS.LineClass ANNS.AlgebraicTopology unitInterval CategoryTheory CategoryTheory.Limits
open TopologicalSpace Opposite
namespace ANNS.ChapterII.AnnularExponential

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 680000
set_option synthInstance.maxHeartbeats 200000

open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open OrderedCech.TopologicalComparison.DegreeOne
attribute [local instance] has_ext

variable {ι : Type} {U : ι → Opens base} (hu : iSup U = ⊤) (hg : Good U)

theorem loopValue_positive (z : ZH) :
    loopValue positiveLoop ℤ (proposition_3_81_one hu hg ℤ z) = positive z := by
  obtain ⟨v,rfl⟩ := (kappa_one_bijective hu (trivializing_of_good hg) ℤ).2 z
  obtain ⟨a,ha,rfl⟩ := cl_surj v
  obtain ⟨c,hc⟩ := DegreeOne.representative (proposition_3_81_one hu hg ℤ (kappa (GX base ℤ) 1 hu (cl a ha)))
  have e : singularToSheaf hu hg ℤ 1 (singularClass c) = kappa (GX base ℤ) 1 hu (cl a ha) := by
    rw [hc]
    exact (proposition_3_81_one hu hg ℤ).symm_apply_apply _
  obtain ⟨r,hr⟩ := covers hu origin
  obtain ⟨n,t,j,h₀,h₁,hj,hj',ht,hs,he⟩ := loop_formula hu hg hu a ha c e r hr positiveLoop
  let P : Subdivision U := ⟨n,t,j,h₀,h₁,ht,hs⟩
  rw [← hc,loopValue_class,he,P.positive_kappa hu a ha,Subdivision.sum]
  have hz : Transition.value a (j n) (j 0) (traverse 0) = 0 := by
    rw [hj,hj']
    obtain ⟨_,b,_,hb,_⟩ := continuous_branches hu a ha
    have hmem : traverse 0 ∈ U r := by rw [← positiveLoop_apply,positiveLoop.source]; exact hr
    apply Int.cast_injective (α := ℂ)
    rw [branch_jump a b hb r r _ hmem hmem,sub_self,Int.cast_zero]
  change _ = (∑ i ∈ Finset.range n,
    Transition.value a (j i) (j (i+1)) (traverse (t (i+1)))) + Transition.value a (j n) (j 0) (traverse 0)
  rw [hz,add_zero]
  apply Finset.sum_congr rfl
  intro i hi
  have h := Finset.mem_range.mp hi
  have hx : traverse (t (i+1)) ∈ meet U ![j i,j (i+1)] := by
    intro k
    fin_cases k
    · exact P.finish i h.le
    · exact P.start (i+1) h
  exact (entry_eq a ![j i,j (i+1)] ⟨_,hx⟩).trans
    (Transition.value_eq _ ![j i,j (i+1)] ⟨_,hx⟩).symm

def singularPair (hu : iSup U = ⊤) (hg : Good U) (z : ZH) : Characters where
  toFun a := evalSingular domain ℤ 1 (proposition_3_81_one hu hg ℤ z)
    (Hurewicz.map origin a.toMul).toAdd
  map_zero' := by
    rw [show (0 : Additive (Pi1 domain origin)).toMul = 1 from rfl,map_one]
    exact map_zero _
  map_add' a b := by
    rw [show (a+b).toMul = a.toMul * b.toMul from rfl,map_mul]
    exact map_add _ (Hurewicz.map origin a.toMul).toAdd (Hurewicz.map origin b.toMul).toAdd

theorem singularPair_eq (z : ZH) :
    singularPair hu hg z = integralCharacter z := by
  apply character_ext
  change evalSingular domain ℤ 1 (proposition_3_81_one hu hg ℤ z)
      (Hurewicz.map origin (loopClass positiveLoop)).toAdd =
    pairing z (Additive.ofMul (loopClass positiveLoop))
  rw [eval_loop (X := base) (G := ℤ),loopValue_positive,pairing_positive]

theorem exercise_II_2_singular (f : HU) (p : Path origin origin) :
    loopValue p ℤ (proposition_3_81_one hu hg ℤ (delta f)) =
      -winding (loopClass (phaseLoop (holomorphicMap f) p)) := by
  rw [← eval_loop]
  change singularPair hu hg (delta f) (Additive.ofMul (loopClass p)) = _
  rw [singularPair_eq,exercise_II_2_i_loop]


/-- Use a cover by balls in the annulus. No triangulation or user-provided cover is needed. -/
def annularComparison : ZH ≃+ ANNS.AlgebraicTopology.SingularCohomology base ℤ 1 :=
  let D := ballChoice (X := base) open_domain.isOpenEmbedding_subtypeVal
  proposition_3_81_one D.property.1 D.property.2 ℤ

theorem exercise_II_2_period (f : HU) (p : Path origin origin) :
    loopValue (X := base) p ℤ (annularComparison (delta f)) =
      -winding (loopClass (phaseLoop (holomorphicMap f) p)) :=
  let D := ballChoice (X := base) open_domain.isOpenEmbedding_subtypeVal
  exercise_II_2_singular D.property.1 D.property.2 f p

theorem exercise_II_2_coordinate :
    loopValue (X := base) positiveLoop ℤ (annularComparison (delta coordinate)) = -1 := by
  let D := ballChoice (X := base) open_domain.isOpenEmbedding_subtypeVal
  exact (loopValue_positive D.property.1 D.property.2 (delta coordinate)).trans
    exercise_II_2_ii_boundary

end ANNS.ChapterII.AnnularExponential
