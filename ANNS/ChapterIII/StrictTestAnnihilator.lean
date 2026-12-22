module

public import ANNS.ChapterIII.SurfaceLogResolution

/-! # ANNS III.2.71–72. Vanishing off a divisor on a possibly nonreduced complex space -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC}
open Modification Cartier Cartier.Pullback LocalEquation Crossings Components
open IdentityGluing.OpenRestriction PointPrincipal
open scoped ENat
attribute [local instance] OpenLift.incl_open
variable {π : T ⟶ R} {ρ : S ⟶ T} {i : T ⟶ R}
    {W Z E G : Set R.space} {A : Set T.space} {x : R.space} {y : T.space}
    {n m k : ℕ} {I : DefiningIdeal R}
open PointBlowup ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.Coherence IdentityGluing
open QuotientCoherence (germAt germAt_res local_relations)
open scoped nonZeroDivisors
variable {U V : Opens R.space} {f g : T ⟶ R} {J : DefiningIdeal T}

/-- A section supported on the zero set of a function is killed
locally by a power of the function. -/
theorem annihilated (h : IsComplexSpace R) (hx : x ∈ U) (hx' : x ∈ V)
    {s : Sections R.space U} {a : Sections R.space V}
    (off : ∀ (y : R.space) (hy : y ∈ U) (hv : y ∈ V),
      R.value ⟨y,hv⟩ a ≠ 0 → germAt R hy s = 0) :
    ∃ n : ℕ, germAt R hx' a ^ n * germAt R hx s = 0 := by
  obtain ⟨D,j,hd,L,fl,G,hG⟩ := local_relations h.coherent (fun _ : Unit => s) hx
  let e := Fintype.equivFin L
  let t := fun l => G (e.symm l) ()
  have ha : a ∈ (vanishing R (ZeroSet (R := R) t)).onOpen V := by
    apply (vanishing_iff _).mpr
    rintro ⟨y,hy⟩ ⟨hy',hz⟩
    by_contra hn
    have hz' := off y (j hy') hy hn
    obtain ⟨w,hw⟩ := (hG y hy').spans (fun _ => 1) (by simp [hz'])
    have eq := congrArg (R.germValue y) (hw ())
    rw [map_sum,map_one] at eq
    apply (zero_ne_one : (0 : ℂ) ≠ 1)
    refine Eq.trans (Finset.sum_eq_zero ?_).symm eq
    intro l _
    have he : R.germValue y (germAt R hy' (G l ())) = 0 := by
      have hh := hz (e l)
      simp only [t,Equiv.symm_apply_apply] at hh
      exact hh
    rw [map_mul,he,mul_zero]
  have hb := (vanishing R _).germ_mem hx' ha
  rw [formula_157 h t hd] at hb
  obtain ⟨n,hn⟩ := hb
  obtain ⟨b,hb⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hn
  refine ⟨n,?_⟩
  change ∑ l, b l * germAt R hd (t l) = germAt R hx' a ^ n at hb
  rw [← hb,Finset.sum_mul]
  apply Finset.sum_eq_zero
  intro l _
  rw [mul_assoc]
  have he : germAt R hd (t l) * germAt R hx s = 0 := by
    simpa only [Fintype.sum_unique, t] using (hG x hd).relations (e.symm l)
  rw [he,mul_zero]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup
