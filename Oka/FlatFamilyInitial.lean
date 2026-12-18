module

public import Oka.FlatCutIndependence
public import Oka.EulerPrefix

/-! When the first cochain term vanishes, flatness of the terms suffices to lift the relations of the first matrix. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FlatFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open _root_.Oka.Grauert.Perfect
variable {R : Type} [CommRing R] {C : Cochains R}

theorem first_matrix (h : TermFlat C) (t : Subsingleton (C.X 0)) (P : Ideal R) :
    InitialLaw C P := by
  rintro I J K A B ⟨F,G,rfl,rfl,s,r⟩ x hx
  have := G.finite
  have e : F.cone (0,x) ∈ P • (⊤ : Submodule R (C.X 0 × (J → R))) := by
    change (F.lift x - C.left 0 0,F.out x) ∈ _
    exact join_multiple (by rw [t.elim (F.lift x - C.left 0 0) 0]; exact Submodule.zero_mem _)
      (Inside.maps_into LinearMap.id hx)
  obtain ⟨⟨u,y⟩,hy,hz⟩ := (Ready.cons s r).correct h e
  have he : F.out y = F.out x := congrArg Prod.snd hz
  refine ⟨x-y,by rw [map_sub,he,sub_self],?_⟩
  rw [sub_sub_cancel]
  exact Inside.of_smul (map_multiple (LinearMap.snd _ _ _) hy)
end Oka.Grauert.FlatFamily
