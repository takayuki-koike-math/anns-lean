module

public import Oka.IdealFamilyPowers

/-! Local equations, powers and zero loci commute with extension of ideals to the source of a morphism. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.IdealFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule Stein.Thickening LocalRank _root_.Oka.Grauert.Uniformity JetInterpolation RegularSequence Parameter Adic ComplexStalk
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {V W : Opens Y} {E : Set Y}
variable {l m : List (Coeff S ⊤)} {L N' : SheafOfModules.{0} S}
variable (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable {P Q : Ideals S} {I : Type} {U : Opens Y}

def pulled (P : Ideals S) : Ideals R := fun x => (P (f x)).map (pullAt u x)

theorem Defines.pulled {v : I → Coeff S U} (h : Defines P v) :
    Defines (pulled u P) (fun j => pull u.σ U (v j)) := by
  intro x hx
  rw [IdealFamily.pulled,h (f x) hx,Nullstellensatz.generated,Ideal.map_span,
    ← range_comp,Nullstellensatz.generated]
  exact congrArg (fun a => Ideal.span (range a)) (funext fun i => pullAt_germ u x hx (v i))

theorem Local.pulled (h : Local P) : Local (pulled u P) := by
  intro x
  obtain ⟨U,hx,I,fI,v,hv⟩ := h (f x)
  exact ⟨pre f U,hx,I,fI,_,hv.pulled u⟩

theorem pulled_power (P : Ideals S) (n : ℕ) :
    pulled u (power D P n) = power T (pulled u P) n := by
  funext x
  let _ := StalkRing.ring D (f x)
  let _ := StalkRing.ring T x
  exact Ideal.map_pow (pullAt u x) (P (f x)) n

theorem zeros_pulled (P : Ideals S) (a : Atlas A) (b : Atlas B) :
    zeros (pulled u P) = f ⁻¹' zeros P := by
  ext x
  rw [mem_preimage,zeros_iff T a,zeros_iff D b,pulled,Ideal.map_le_iff_le_comap,local_pullAt]

theorem pulled_list (l : List (Coeff S ⊤)) (x : X) :
    pulled u (fun y => germIdeal y l) x = germIdeal x (l.map (pull u.σ ⊤)) := by
  apply eq_of_forall_ge_iff
  intro K
  rw [pulled,Ideal.map_le_iff_le_comap,germIdeal_le,germIdeal_le]
  simp only [Ideal.mem_comap,List.forall_mem_map]
  exact forall_congr' fun z => forall_congr' fun _ =>
    iff_of_eq (congrArg (fun a => a ∈ K) (pullAt_global u x z))
end Oka.Grauert.IdealFamily
