module

public import ANNSUedaBridge.FormalIVFamilyPull
public import ANNS.ChapterIII.ModelStalk

/-! # ANNS IV.2.14. Descent of uniform membership along an open immersion -/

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

namespace Frisch
variable {R : LocRingSpC} {K : Set R.space} {x y : R.space}
variable {U V W : Opens R.space} {m n : ℕ} {I : Type}

open LocalCoordinates
variable {T : LocRingSpC} {D : Ideals T} {f : Family T} {L : Set T.space}

theorem Modulo.congr {I J : Ideals R} {g : Family R}
    (m : Modulo I g x) (e : ∀ᶠ y in 𝓝 x, I y = J y) : Modulo J g x := by
  obtain ⟨a,t,l⟩ := m
  refine ⟨a,t,?_⟩
  filter_upwards [l,e] with y hy ey
  rwa [← ey]

theorem UniformAt.congr {I J : Ideals R} (m : UniformAt K I x)
    (e : ∀ᶠ y in 𝓝 x, J y = I y) : UniformAt K J x := by
  intro W w
  obtain ⟨U,u,o,l⟩ := mem_nhds_iff.mp e
  obtain ⟨V,v,t⟩ := m (W ∩ U) (inter_mem w (o.mem_nhds l))
  refine ⟨V ∩ U,inter_mem v (o.mem_nhds l),?_⟩
  intro g h b y ky vy
  have z : ∀ p ∈ K, p ∈ W ∩ U → Modulo I g p := fun p kp r =>
    (h p kp r.1).congr (mem_of_superset (o.mem_nhds r.2) u)
  have k := t g z (by rwa [← e.self_of_nhds]) y ky vy.1
  exact (show J y = I y from u vy.2).symm ▸ k

variable (j : R ⟶ T) [o : LocallyRingedSpace.IsOpenImmersion j.val]

theorem member_transfer :
    transport j f x ∈ transfer j D x ↔ f (j.val.base x) ∈ D (j.val.base x) := by
  change _ ∈ (Ideal.map (localMap j x) (D (j.val.base x))).comap (localMap j x) ↔ _
  have e : Bijective (localMap j x) := (openStalk j x).bijective
  rw [Ideal.comap_map_of_bijective _ e]

theorem UniformAt.descend (r : UniformAt (j.val.base ⁻¹' L) (transfer j D) x) :
    UniformAt L D (j.val.base x) := by
  intro W w
  have i : IsOpenEmbedding j.val.base := o.base_open
  obtain ⟨V,v,t⟩ := r (j.val.base ⁻¹' W) (i.continuous.continuousAt w)
  refine ⟨j.val.base '' V,i.isOpenMap.image_mem_nhds v,?_⟩
  rintro g h b _ l ⟨y,hy,rfl⟩
  exact (member_transfer j).mp (t (transport j g)
    (fun q k u => (h _ k u).transport j) ((member_transfer j).mpr b) y l hy)

end Frisch

end ANNS.ChapterIV.SteinLimit
