import ANNS.ChapterIII.BundleOperations

noncomputable section

open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.ComplexGeometry
open scoped Manifold ContDiff Topology Classical

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Atlas X} {B : Atlas Y} {n m : ℕ}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

open CategoryTheory TopologicalSpace HolBundle
open ANNS.ChapterII.Ringed
open scoped LinearAlgebra.Projectivization

example (P : Object A n) (Q : Object A m) :
    (Modules.tensor Q.sheaf).obj P.sheaf ≅ (Presentation.Tensor.bundle P.data Q.data).sheaf :=
  Presentation.Tensor.iso P.data Q.data

example (L M : Object A 1) :
    bundleClass (Line.tensor L M) = bundleClass L + bundleClass M :=
  Line.bundle_tensor L M

example (L : Object A 1) (k : ℤ) :
    bundleClass (Line.zpower L k) = k • bundleClass L :=
  Line.bundle_zpower L k

example (h : A.Pure n) (E : Object A m) : Tangent.omegaWith h 0 E ≅ E.sheaf :=
  Tangent.omegaWithZero h E

example (h : A.Pure n) : (Tangent.canonical h).sheaf ≅ Tangent.omega h n :=
  Tangent.canonicalIso h

example (h : A.Pure n) (p : X) (x : Tangent.window h p) (i j : Fin n) :
    Presentation.Dual.apply (V := (Tangent.bundle h).V) x.val
      ((Tangent.dzFrame h p).basis x i) ((Tangent.partialFrame h p).basis x j) =
        if i = j then 1 else 0 :=
  Tangent.duality h p x i j

open Tautological

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (b : E ≃L[ℂ] H (n+1))

example : IsProperMap (beta b) := proper b

example (i : Fin (n+1)) (u : H n) (t : ℂ) :
    let v := b (beta b (param b (ProjectiveAtlas.frame b i) u t))
    v i = t ∧ ∀ j : Fin n, v (i.succAbove j) = t * u j :=
  formula_144 b i u t

example : (ProjectiveAtlas.atlas b).Biholo (hypersurface b).atlas :=
  exceptionalIso b

example (v : Total b) :
    (structureAtlas b).LocallyBiholomorphicAt (Atlas.via b) (beta b) v ↔
    beta b v ≠ 0 ∨ n = 0 :=
  local_iff b v

example (d : E ≃L[ℂ] H 1) : (structureAtlas d).Biholo (Atlas.via d) := curveIso d
