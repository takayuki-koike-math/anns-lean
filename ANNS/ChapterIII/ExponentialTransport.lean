module

public import ANNS.ChapterIII.ExponentialGerm

/-! # ANNS III.2.137. Functoriality in local rings and restriction to the smooth ambient space -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Picard
open ANNS.LineClass (Exp period period_ne)
open Function
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4600
set_option maxHeartbeats 1800000

variable {z w : LocalRing R x}

theorem Graph.map {y : T.space} (g : Graph z w)
    (φ : LocalRing R x →+* LocalRing T y) [IsLocalHom φ]
    (hc : ∀ c, φ (scalar R x c) = scalar T y c) :
    Graph (φ z) (φ w) := by
  obtain ⟨p,ψ,hψ,hd,rfl,rfl⟩ := g
  exact ⟨p,φ.comp ψ,inferInstance,fun c => by rw [RingHom.comp_apply,hd,hc],rfl,rfl⟩

theorem Graph.pull (i : R ⟶ T) (p : R.space) {z w : LocalRing T (i.val.base p)}
    (g : Graph z w) : Graph (localMap i p z) (localMap i p w) := by
  let _ : IsLocalHom (localMap i p) := i.val.prop p
  exact g.map _ (local_scalar i p)

theorem Graph.openImage (i : R ⟶ T) [LocallyRingedSpace.IsOpenImmersion i.val]
    (p : R.space) {z w : LocalRing T (i.val.base p)}
    (g : Graph (openStalk i p z) (openStalk i p w)) : Graph z w := by
  let e := openStalk i p
  have hc (c : ℂ) : e.symm (scalar R p c) = scalar T (i.val.base p) c :=
    e.symm_apply_eq.mpr (local_scalar i p c).symm
  let _ : IsLocalHom e.symm.toRingHom := IsLocalHom.of_surjective _ e.symm.surjective
  have h := g.map e.symm.toRingHom hc
  change Graph (e.symm (e z)) (e.symm (e w)) at h
  rwa [e.symm_apply_apply,e.symm_apply_apply] at h

theorem graph_global (h : Modeled R) (s : Sections R.space ⊤) :
    ∃ t : Sections R.space ⊤, ∀ p, Graph (globalGerm R p s) (globalGerm R p t) := by
  let a := fun _ : Fin 1 => s
  let h' : ∀ p, tuple a p ∈ lineDomain := fun _ => trivial
  let i := toModel h a h'
  refine ⟨pull i eSection, fun p => ⟨i.val.base p,localMap i p,i.val.prop p,local_scalar i p,
    ?_,local_global i p _⟩⟩
  exact (local_global i p _).trans (congrArg (globalGerm R p) (toModel_pull h a h' 0))

theorem graph_smooth (h : Modeled R) (s t : Sections R.space U)
    (he : ∀ p : U, R.value p t = e0 (R.value p s)) (p : U) :
    Graph (germAt R p.property s) (germAt R p.property t) := by
  let i := LocRingSpC.inclusion R U
  let _ := OpenLift.incl_open R U
  let a (r : Sections R.space U) := onWindow (fun _ : Fin 1 => r) le_rfl 0
  have hv (r : Sections R.space U) (x : U) :
      (R.restrict U).germValue x (globalGerm (R.restrict U) x (a r)) = R.value x r :=
    tuple_value (fun _ : Fin 1 => r) le_rfl x 0
  obtain ⟨v,hv'⟩ := graph_global (h.restrict U) (a s)
  have ev : v = a t := by
    apply ((h.restrict U).sections ⊤).injective
    apply Subtype.ext
    funext y
    exact (hv' y.val).value.trans (by rw [hv,← he,← hv t]; rfl)
  subst v
  apply Graph.openImage i p
  have ha (r : Sections R.space U) :
      globalGerm (R.restrict U) p (a r) = openStalk i p (germAt R p.property r) :=
    ClosedChart.germ_pull i (U:=U) (fun q => q.property) r p
  rw [← ha,← ha]
  exact hv' p

end Picard

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
