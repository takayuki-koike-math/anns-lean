module

public import ANNSUedaBridge.FormalIVInverse
public import ANNSUedaBridge.FormalIVCompactLift
public import Oka.CompactTraceLocal

/-! # ANNS IV.2.14. Local and common representatives of inverse-image sections -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option Elab.async false

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Filter Topology
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry
open Coherence QuotientCoherence

namespace Near
variable {R : LocRingSpC} {K L M : Set R.space} {U V W : Opens R.space} {x : R.space}

open Oka.Grauert.CompactTrace (tr)
open TopCat.Presheaf

def traceRestriction (i : K ⊆ (U : Set R.space)) :
    Ringed.Sections R.space U →+* SectionsOn R K :=
  let j : (⊤ : Opens K) ≤ tr K U := fun p _ => i p.property
  ((inverse R K).presheaf.map (homOfLE j).op).hom.comp (traceUnit R K U)

theorem traceRestriction_germ (i : K ⊆ (U : Set R.space)) (s : Ringed.Sections R.space U)
    (p : K) : traceGerm R K p (traceRestriction i s) = germAt R (i p.property) s := by
  let j : (⊤ : Opens K) ≤ tr K U := fun y _ => i y.property
  apply (tracePoint_bijective R K p).1
  rw [traceGerm_value,tracePoint_germ]
  exact (inverse R K).presheaf.germ_res_apply (homOfLE j) p trivial _

def restrictAmbient (i : V ≤ U) (s : Ringed.Sections R.space U) :
    Ringed.Sections R.space V := R.space.presheaf.map (homOfLE i).op s

theorem restrictAmbient_germ (i : V ≤ U) (s : Ringed.Sections R.space U) (hx : x ∈ V) :
    germAt R hx (restrictAmbient i s) = germAt R (i hx) s := germAt_res i hx s

theorem trace_local (s : SectionsOn R K) : Local (fun p => traceGerm R K p s) := by
  intro x hx
  let p : K := ⟨x,hx⟩
  obtain ⟨U,hp,a,ha⟩ := R.space.presheaf.exists_germ_eq (traceGerm R K p s)
  have e := traceGerm_value s p
  rw [← ha,tracePoint_germ] at e
  obtain ⟨D,hd,i,j,he⟩ := (inverse R K).presheaf.germ_eq p hp trivial _ _ e
  obtain ⟨V,hv,rfl⟩ := Oka.Grauert.CompactTrace.extend (Z := K) (B := U) i.le
  refine ⟨V,restrictAmbient (R := R) hv a,hd,?_⟩
  intro y hy b
  let q : K := ⟨y,hy⟩
  rw [restrictAmbient_germ]
  apply (tracePoint_bijective R K q).1
  rw [traceGerm_value,tracePoint_germ]
  exact ((inverse R K).presheaf.germ_res_apply j q b s).symm.trans
    ((congrArg ((inverse R K).presheaf.germ (tr K V) q b) he.symm).trans
      ((inverse R K).presheaf.germ_res_apply i q b _))

variable [T2Space R.space]

def traceMap (k : IsCompact K) : SectionsOn R K →+* Sec R K where
  toFun s := ⟨fun p => traceGerm R K p s,represented k (trace_local s)⟩
  map_one' := Subtype.ext (funext fun p => map_one (traceGerm R K p))
  map_zero' := Subtype.ext (funext fun p => map_zero (traceGerm R K p))
  map_add' s t := Subtype.ext (funext fun p => map_add (traceGerm R K p) s t)
  map_mul' s t := Subtype.ext (funext fun p => map_mul (traceGerm R K p) s t)

theorem traceMap_restriction (k : IsCompact K) (i : K ⊆ (U : Set R.space))
    (s : Ringed.Sections R.space U) :
    traceMap k (traceRestriction i s) = ofOpen i s :=
  Near.ext fun y hy => traceRestriction_germ i s ⟨y,hy⟩

def inverseEquiv (k : IsCompact K) : SectionsOn R K ≃+* Sec R K := by
  apply RingEquiv.ofBijective (traceMap k)
  constructor
  · intro s t eq
    exact trace_ext fun p => congrArg (ev p.property) eq
  · intro z
    obtain ⟨U,i,s,rfl⟩ := rep z
    exact ⟨traceRestriction i s,traceMap_restriction k i s⟩

theorem inverseEquiv_open (k : IsCompact K) (i : K ⊆ (U : Set R.space))
    (s : Ringed.Sections R.space U) :
    inverseEquiv k (traceRestriction i s) = ofOpen i s :=
  traceMap_restriction k i s

end Near

end ANNS.ChapterIV.SteinLimit
