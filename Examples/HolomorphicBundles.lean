import ANNS.ChapterIII.HolomorphicBundles

noncomputable section

open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.ComplexGeometry
open scoped Manifold ContDiff Topology Classical

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Atlas X} {B : Atlas Y} {n m : ℕ}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096

open CategoryTheory TopologicalSpace Bundle
open ANNS.ChapterII.Ringed HolBundle

example (r : ℕ) : Function.Bijective (HolBundle.sections A r) := theorem_2_12 A r

example (M : Modules.Mod (InternalHom.space A.functions)) (h : Modules.Rank M 0) :
    M ≅ (Gluing.ofModule h).sheaf := Gluing.sectionIso h

variable {r s : ℕ} (P : Object A r) (Q : Object A s)

example (U : Opens X) (e : P.data.Frame U) :
    ChartPair A P.data.total e.trivialization := e.charts

example {U T : Opens X} (e : P.data.Frame U) (h : T ≤ U)
    (a : Descent.Frame.sec P.sheaf T) :
    ∃! v : Fin r → A.functions.ring T, ∑ i, v i • e.basisChart.basis h i = a :=
  e.unique h a

example : (P.sheaf ⟶ Q.sheaf) ≃
    {f : ∀ x, P.V x →ₗ[ℂ] Q.V x // P.data.IsMap Q.data f} :=
  P.data.homEquiv Q.data

attribute [local instance] PointFiber.fiberModule

example (x : X) : PointFiber.fiber A.object x P.sheaf ≃ₗ[ℂ] P.V x :=
  P.data.formula_143 x

example (a : P.sheaf ⟶ Q.sheaf) (x : X) (z : PointFiber.fiber A.object x P.sheaf) :
    Q.data.formula_143 x (PointFiber.fiberMap (S := A.object) x a z) =
      P.data.onFibers Q.data a x (P.data.formula_143 x z) :=
  P.data.formula_143_map Q.data a x z
