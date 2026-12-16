import ANNS.ChapterII.StalkBasisFree

open CategoryTheory TopologicalSpace ANNS ANNS.ChapterII

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000
open AlgebraicGeometry Ringed Ringed.Modules Ringed.Descent
open Frame RankDescent Twist.LocalCoordinates
open scoped TensorProduct
universe u
variable {X Y : RingedSpace.{u}} {U : Opens X} (x : X)
variable (M N : Modules.Mod X)

-- A pure tensor in the sheafified tensor has the expected germ.
example (hx : x ∈ U) (a : sec M U) (b : sec N U) :
    TensorStalk.tensorEquiv M N x (germ _ hx (pureTensor a b)) =
      germ M hx a ⊗ₜ[X.presheaf.stalk x] germ N hx b :=
  TensorStalk.tensorEquiv_pure hx a b

-- To prove flatness, it suffices to give an algebraic proof at each point.
example (h : ∀ x : X, Module.Flat (X.presheaf.stalk x) (stalk M x)) :
    Modules.Flat M := (TensorStalk.flat_iff M).mpr h

-- There is no finiteness assumption on the family of generators.
example {I : Type u} (e : M.over U ≅ Twist.localFree U I) (hx : x ∈ U) :
    Nonempty (Module.Basis I (X.presheaf.stalk x) (stalk M x)) :=
  ⟨StalkBasis.basis e hx⟩

example (h : Modules.LocallyFree M) : Modules.Flat M :=
  StalkBasis.flat h
