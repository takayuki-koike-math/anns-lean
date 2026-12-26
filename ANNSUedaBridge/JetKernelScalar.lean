module

public import ANNSUedaBridge.JetKernelSource

/-! # ANNS IV.2.29. Scalar actions and linearity of the finite restrictions -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Filter Topology
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open ANNS.ChapterIV.JetTopology
open FormalPrinciple.Change

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option Elab.async false

open Intrinsic JetStage
open FormalSpace.Completed ModuleTower Cartier.Pullback
open CategoryTheory.Limits
open FormalModules ANNS.ChapterIV
namespace JetCohomology

open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
variable {X Y : TopCat.{0}} {ι : Type} {R : LocRingSpC} {M N : Sh R}
open FormalSpace
variable {J : DefiningIdeal R} {P : Sh R} {m n : ℕ}


open Oka.Grauert.Serre

theorem inverse_additive (J : DefiningIdeal R) : (invImage J).Additive :=
  Along.additive (X := R.space.toTopCat) J.support

attribute [local instance] inverse_additive

/-- The action of complex constants on the inverse image is the pullback
of their action on the ambient representative. -/
abbrev centerModule (J : DefiningIdeal R) (M : Sh R) (q : ℕ) :
    Module ℂ (onCenter J M q) where
  smul z x := Sheaf.H.map ((invImage J).map (mult M (R.scalar z))) q x
  one_smul x := by
    change Sheaf.H.map ((invImage J).map (mult M (R.scalar 1))) q x = _
    rw [map_one,mult_one,CategoryTheory.Functor.map_id,Sheaf.H.map_id_apply]
  mul_smul a b x := by
    change Sheaf.H.map ((invImage J).map (mult M (R.scalar (a*b)))) q x = _
    rw [map_mul,mult_mul,Functor.map_comp,Sheaf.H.map_comp_apply]
    rfl
  smul_zero a := map_zero _
  smul_add a x y := map_add _ x y
  add_smul a b x := by
    change Sheaf.H.map ((invImage J).map (mult M (R.scalar (a+b)))) q x = _
    rw [map_add,mult_add,Functor.map_add,Sheaf.H.map_add_apply]
    rfl
  zero_smul x := by
    have e := Sheaf.H.map_add_apply ((invImage J).map (mult M (R.scalar 0)))
      ((invImage J).map (mult M (R.scalar 0))) x
    rw [← Functor.map_add,← mult_add,← map_add R.scalar,add_zero] at e
    exact add_eq_left.mp e.symm

abbrev jetModule (J : DefiningIdeal R) (M : Sh R) (q n : ℕ) :
    Module ℂ (onJet J M q n) :=
  centerModule J (Powers.quotient J M n) q

attribute [local instance] centerModule jetModule

def centerMap (J : DefiningIdeal R) (f : M ⟶ N) (q : ℕ) :
    onCenter J M q →ₗ[ℂ] onCenter J N q where
  toFun := Sheaf.H.map ((invImage J).map ((additive R).map f)) q
  map_add' := map_add _
  map_smul' z x := by
    change Sheaf.H.map ((invImage J).map ((additive R).map f)) q
      (Sheaf.H.map ((invImage J).map (mult M (R.scalar z))) q x) =
        Sheaf.H.map ((invImage J).map (mult N (R.scalar z))) q
        (Sheaf.H.map ((invImage J).map ((additive R).map f)) q x)
    rw [← Sheaf.H.map_comp_apply,← Sheaf.H.map_comp_apply,
      ← Functor.map_comp,← Functor.map_comp]
    exact congrArg (fun t => Sheaf.H.map ((invImage J).map t) q x) (mult_natural (R.scalar z) f)

def rhoLinear (J : DefiningIdeal R) (M : Sh R) (q n : ℕ) :
    onCenter J M q →ₗ[ℂ] onJet J M q n :=
  centerMap J (Powers.proj J M n) q

end JetCohomology
end ANNS.ChapterIV.SteinLimit
