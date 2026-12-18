module

public import Oka.AnalyticSpaceTestFactor
public import Oka.AnalyticSpaceTestExtension
public import Oka.AnalyticSpaceTestRealize

/-! A common one-point analytic source for two local maps to an arbitrary Artin test ring. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Normalize AnalyticGerm


namespace Infinitesimal
variable {W X Y Z : AnalyticSpace}

open Cartesian
variable {x : X} {z : Z}
variable {C : Type} [CommRing C] [IsLocalRing C] [IsArtinianRing C]

theorem pair (α : X.LocalRing x →+* C) (β : Z.LocalRing z →+* C)
    (l : IsLocalHom α) (r : IsLocalHom β)
    (e : ∀ w : ℂ, α (X.scalarAt x w) = β (Z.scalarAt z w)) :
    ∃ (D : AnalyticSpace) (_ : Subsingleton D) (t : D) (v : D.LocalRing t →+* C),
      Function.Injective v ∧ Factors α v ∧ Factors β v := by
  let a := ambient x
  let b := ambient z
  let h := Cartesian.atlas a.atlas b.atlas
  let P := ofReduced h
  let p : P := (a.p,b.p)
  let i := ProductGerm.fst a.atlas b.atlas a.p b.p
  let j := ProductGerm.snd a.atlas b.atlas a.p b.p
  have c (w) : (α.comp a.π) (scalar a.atlas a.p w) =
      (β.comp b.π) (scalar b.atlas b.p w) := by
    rw [RingHom.comp_apply,RingHom.comp_apply,a.constants,b.constants,e]
  have l' : IsLocalHom (α.comp a.π) := by
    let _ : IsLocalHom a.π := a.local
    exact RingHom.isLocalHom_comp α a.π
  have r' : IsLocalHom (β.comp b.π) := by
    let _ : IsLocalHom b.π := b.local
    exact RingHom.isLocalHom_comp β b.π
  obtain ⟨θ,k,f,g⟩ := artin_extension a.atlas b.atlas _ _ l' r' c
  obtain ⟨D,d,t,v,w,_,hw,m,o⟩ := realize_map (X := P) (x := p) θ k
  refine ⟨D,d,t,w,hw,?_,?_⟩
  · refine factors α l w hw a (v.comp i) (fun s => (m (i s)).trans (f s)) fun y => ?_
    have u : i (scalar a.atlas a.p y) = P.scalarAt p y :=
      onStalk_scalar (fstMap a.atlas b.atlas) h a.atlas (a.p,b.p) y
    exact (congrArg v u).trans (o y)
  refine factors β r w hw b (v.comp j) (fun s => (m (j s)).trans (g s)) fun y => ?_
  have u : j (scalar b.atlas b.p y) = P.scalarAt p y :=
    onStalk_scalar (sndMap a.atlas b.atlas) h b.atlas (a.p,b.p) y
  exact (congrArg v u).trans (o y)
end Infinitesimal
end Oka.Grauert.AnalyticSpace
