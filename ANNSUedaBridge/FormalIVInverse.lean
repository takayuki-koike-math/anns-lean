module

public import ANNSUedaBridge.FormalIVNear
public import ANNS.ChapterII.PullbackStalkSource
public import Oka.CompactTraceSections

/-! # ANNS IV.2.14. Ring-valued inverse image along the inclusion of a subset -/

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

open PullbackStalk
open Oka.Grauert.CompactTrace (incl tr)

abbrev inverse (R : LocRingSpC) (K : Set R.space) :=
  (TopCat.Sheaf.pullback CommRingCat (incl K)).obj R.space.sheaf

abbrev subspace (R : LocRingSpC) (K : Set R.space) :=
  definition_3_89 (TopCat.of K) (inverse R K)

def inclusion (R : LocRingSpC) (K : Set R.space) :
    subspace R K ⟶ R.space.toRingedSpace :=
  definition_3_92 (incl K)
    ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat (incl K)).unit.app R.space.sheaf)

abbrev SectionsOn (R : LocRingSpC) (K : Set R.space) :=
  (inverse R K).presheaf.obj (op ⊤)

def traceUnit (R : LocRingSpC) (K : Set R.space) (U : Opens R.space) :
    Ringed.Sections R.space U →+* (inverse R K).presheaf.obj (op (tr K U)) :=
  ((inclusion R K).hom.c.app (op U)).hom

def tracePoint (R : LocRingSpC) (K : Set R.space) (p : K) :
    LocalRing R p.val →+* (inverse R K).presheaf.stalk p :=
  (unitPoint (inclusion R K) p).hom

theorem tracePoint_bijective (R : LocRingSpC) (K : Set R.space) (p : K) :
    Bijective (tracePoint R K p) :=
  (ConcreteCategory.isIso_iff_bijective _).mp (unitPoint_iso (inclusion R K) p)

theorem tracePoint_germ (K : Set R.space) (p : K) (hp : p.val ∈ U)
    (s : Ringed.Sections R.space U) :
    tracePoint R K p (germAt R hp s) =
      (inverse R K).presheaf.germ (tr K U) p hp (traceUnit R K U s) :=
  ConcreteCategory.congr_hom (unitPoint_germ (inclusion R K) p hp) s

def traceGerm (R : LocRingSpC) (K : Set R.space) (p : K) :
    SectionsOn R K →+* LocalRing R p.val :=
  let e := RingEquiv.ofBijective (tracePoint R K p) (tracePoint_bijective R K p)
  e.symm.toRingHom.comp ((inverse R K).presheaf.germ ⊤ p trivial).hom

theorem traceGerm_value (s : SectionsOn R K) (p : K) :
    tracePoint R K p (traceGerm R K p s) =
      (inverse R K).presheaf.germ ⊤ p trivial s :=
  (RingEquiv.ofBijective _ (tracePoint_bijective R K p)).apply_symm_apply _

theorem trace_ext {s t : SectionsOn R K}
    (h : ∀ p, traceGerm R K p s = traceGerm R K p t) : s = t := by
  apply TopCat.Presheaf.section_ext (inverse R K) ⊤
  intro p _
  rw [← traceGerm_value,← traceGerm_value,h]

end Near

end ANNS.ChapterIV.SteinLimit
