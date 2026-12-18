module

public import Oka.VariationNilpotent

/-! For locally isolated equations a germ of a map is constant on the reduction iff all the pulled-back equations are nilpotent. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Variation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Parameter ComplexStalk Adic StalkRing StalkModule RingTheory.Sequence Stein.Open Locality LocalAdic RegularSequence Flatness
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable (x : X)

theorem nil_pull {U : Opens Y} (h : f x ∈ U) (v : Coeff (Open.ring U S) ⊤) :
    IsNilpotent (pullAt u x (StalkRing.fromOpen S U ⟨f x,h⟩
      (global (Open.ring U S) ⟨f x,h⟩ v))) ↔
    ∀ᶠ y in 𝓝 x, ∀ hy : f y ∈ U, Parameter.value (openThick D U) v ⟨f y,hy⟩ = 0 := by
  rw [global,StalkRing.fromOpen_germ,pullAt_germ,nil_iff T]
  apply eventually_congr
  filter_upwards with y
  have he (hy : f y ∈ U) :
      StalkRing.eval T y (StalkRing.germ R
        (show y ∈ pre f (up U ⊤) from (up_mem U ⟨f y,hy⟩).mpr trivial)
          (pull u.σ (up U ⊤) v)) = Parameter.value (openThick D U) v ⟨f y,hy⟩ := by
    rw [← pullAt_germ u y ((up_mem U ⟨f y,hy⟩).mpr (show (⟨f y,hy⟩ : U) ∈ (⊤ : Opens U) from trivial)),eval_pullAt]
    exact (congrArg (StalkRing.eval D (f y))
      (StalkRing.fromOpen_germ S U ⟨f y,hy⟩ (show (⟨f y,hy⟩ : U) ∈ (⊤ : Opens U) from trivial)
        v).symm).trans ((open_eval U D _ _).trans (eval_global _ _ _))
  constructor
  · intro e hy
    exact (he hy).symm.trans (e _)
  · intro e hy
    exact (he (up_le U hy)).trans (e _)

variable (P : Equations S (f x) (maximal D (f x)))

theorem constant_iff (t : P.closedAt D) :
    (∀ᶠ y in 𝓝 x, f y = f x) ↔ ∀ r ∈ Flatness.pulled u x P, IsNilpotent r := by
  simp only [Flatness.pulled,LocalBase.localGerms,List.forall_mem_map]
  constructor
  · intro e v hv
    apply (nil_pull u x P.mem v).mpr
    have hv' := (P.vanishes_iff D).mpr le_rfl v hv
    filter_upwards [e] with y hy h
    exact (congrArg (Parameter.value (openThick D P.U) v) (Subtype.ext hy)).trans hv'
  · intro e
    have a : ∀ᶠ y in 𝓝 x, ∀ z ∈ P.list,
        ∀ hy : f y ∈ P.U, Parameter.value (openThick D P.U) z ⟨f y,hy⟩ = 0 :=
      (eventually_all_finite P.list.finite_toSet).mpr (fun z hz => (nil_pull u x P.mem z).mp (e z hz))
    filter_upwards [a,(pre f P.U).isOpen.mem_nhds (show x ∈ pre f P.U from P.mem)] with y hy h
    exact congrArg Subtype.val (t ⟨f y,h⟩ (fun z hz => hy z hz h))
end Oka.Grauert.Variation
