module

public import Oka.GenerationDetection
public import Oka.SupportQuotientMap
public import Oka.FibrePairGenerators

/-! Test the global generation of a relative ideal by evaluation at a point. The same test works on every locally nilpotent thickening. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Generation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan FibrePairs Remmert SupportedFibres
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {x y : X} {Z E : Set X} {U P : Opens X}
variable (T : Thickening R A) (i : E ⊆ Z) (j : ({x} : Set X) ⊆ Z)

abbrev test : relativeIdeal T i ⟶ (Layers.forget T).obj (QuotientSheaf A {x}) :=
  (Layers.forget T).map (kernel.ι (SupportedFibres.restrict A i) ≫ SupportedFibres.restrict A j)

theorem killed_of_agree (hy : y ∈ E) (h : Agree A f Z x y) : Killed (test T i j) := by
  intro t
  let s := action (kernel.ι (SupportedFibres.restrict A i)) ⊤ t
  have e : action (SupportedFibres.restrict A i) ⊤ s = 0 := by
    unfold s
    rw [action_comp,kernel.condition]
    rfl
  change action (SupportedFibres.restrict A j) ⊤ s = 0
  apply values_zero
  rintro ⟨z,hz⟩ (hx : z = x)
  subst z
  rw [restriction_value,h ⊤ trivial trivial _ (i hy) s,← restriction_value i _ hy s,e,value_zero]

theorem local_unit (h : Disjoint (U : Set X) E) :
    ∃ t : Sec (relativeIdeal T i) U, action (test T i j) U t =
      action (quotientMap A {x}) U (1 : Coeff A.R U) := by
  let s := action (quotientMap A Z) U (1 : Coeff A.R U)
  have hs : action (SupportedFibres.restrict A i) U s = 0 := by
    unfold s
    rw [action_comp,quotient_restrict]
    exact (quotient_zero_iff E _).mpr (fun z hz => (disjoint_left.mp h z.property hz).elim)
  obtain ⟨t,ht⟩ := SiteSections.exists_kernelSection (SupportedFibres.restrict A i) U s hs
  refine ⟨t,?_⟩
  change action (SupportedFibres.restrict A j) U
    (action (kernel.ι (SupportedFibres.restrict A i)) U t) = _
  change action (kernel.ι (SupportedFibres.restrict A i)) U t = s at ht
  rw [ht]
  unfold s
  rw [action_comp,quotient_restrict]

include j in
theorem fails (he : IsClosed E) (hx : x ∉ E) (hy : y ∈ E) (h : Agree A f Z x y) :
    ¬Generated (relativeIdeal T i) x := by
  intro hg
  let W : Opens X := ⟨Eᶜ,he.isOpen_compl⟩
  obtain ⟨t,ht⟩ := local_unit T i j (U := W) disjoint_compl_left
  obtain ⟨P,l,hp,e⟩ := local_zero hg (killed_of_agree T i j hy h) t hx
  rw [ht] at e
  change rst (QuotientSheaf A {x}) l (action (quotientMap A {x}) W (1 : Coeff A.R W)) = 0 at e
  have z := congrArg (value ⟨x,hp⟩ (mem_singleton x)) e
  rw [value_zero,value_res,value_map,map_one] at z
  exact one_ne_zero z
end Oka.Grauert.Generation
