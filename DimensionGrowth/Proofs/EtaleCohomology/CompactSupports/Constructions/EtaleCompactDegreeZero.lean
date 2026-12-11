/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Sites.Stalks.EtaleOpenExtension

/-! Vanishing of the zero-th compactly supported étale cohomology of a
locally constant module sheaf on a preirreducible open whose image is not
closed. For a compactification `j`, the cohomology is computed as
`H⁰(S,j_!F)` using the actual sheaf-theoretic extension by zero. -/

@[expose] public noncomputable section

universe u
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

namespace DimensionGrowth.EtaleCompactSections

variable {X S : Scheme.{u}} (j : X ⟶ S) [IsOpenImmersion j] [PreirreducibleSpace X]
variable {R : Type u} [Ring R]

/-- A locally constant sheaf on a preirreducible open adjoining a boundary point has no
nonzero sections of its extension by zero on the ambient scheme. -/
theorem extensionByZero_globalSections_isZero (boundary : ∃ x ∈ closure (Set.range j), x ∉ Set.range j)
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} R)) {P : ObjectProperty (ModuleCat.{u} R)}
    (lisse : F.IsLocallyConstantIn X.smallEtaleTopology P) :
    IsZero (((extensionByZero j R).obj F).obj.obj (op (baseObject S))) := by
  let D := openSite j
  let G := (extensionByZero j R).obj F
  let H := (D.sheafPushforwardContinuous (ModuleCat.{u} R) X.smallEtaleTopology S.smallEtaleTopology).obj G
  let U := D.obj (baseObject X)
  have hj : U.hom = j := Category.id_comp j
  have hH : H.IsLocallyConstantIn X.smallEtaleTopology P := lisse.of_iso (restrictionIso j F)
  apply ModuleCat.isZero_iff_subsingleton.mpr
  apply subsingleton_of_forall_eq 0
  intro s
  obtain ⟨x,hcl,hx⟩ := boundary
  obtain ⟨V,v,hvx,hv⟩ := exists_zero_neighbourhood G (geometricPoint x) (extensionByZero_boundary j F x hx) s
  have hmem : x ∈ Set.range V.hom := ⟨v,hvx.trans (geometricPoint_image x)⟩
  obtain ⟨_,hb,y,rfl⟩ := mem_closure_iff.mp hcl (Set.range V.hom) V.hom.isOpenMap.isOpen_range hmem
  apply eq_zero_of_restrict_of_boundary G U s _ (fun y hy ↦ extensionByZero_boundary j F y (hj ▸ hy))
  let t : H.obj.obj (op (baseObject X)) := G.obj.map (toBase U).op s
  apply section_eq_zero_of_dense_on H ((H.isLocallyConstantIn_iff P).mp hH (baseObject X)) t
  intro W g hW
  obtain ⟨w₀⟩ := (bot_not_cover_iff W).mp hW
  let a : W.left ⟶ S := W.hom ≫ j
  have : Etale a := inferInstanceAs (Etale (W.hom ≫ j))
  let b := pullback.fst a V.hom
  let c := pullback.snd a V.hom
  let Z : X.Etale := Scheme.Etale.mk (b ≫ W.hom)
  let d : Z ⟶ W := MorphismProperty.Over.homMk b rfl
  let e : D.obj Z ⟶ V := MorphismProperty.Over.homMk c
    (pullback.condition.symm.trans (Category.assoc b W.hom j).symm)
  have nonemptyZ : Nonempty Z.left := by
    obtain ⟨_,⟨w,rfl⟩,hw⟩ := nonempty_preirreducible_inter (X := X) W.hom.isOpenMap.isOpen_range
      (V.hom.isOpenMap.isOpen_range.preimage j.continuous) ⟨W.hom w₀,w₀,rfl⟩
      (show (j ⁻¹' Set.range V.hom).Nonempty from ⟨y,hb⟩)
    have hw' : w ∈ Set.range (pullback.fst a V.hom) := by rw [Scheme.Pullback.range_fst]; exact hw
    exact ⟨hw'.choose⟩
  refine ⟨Z,d,(bot_not_cover_iff Z).mpr nonemptyZ,?_⟩
  change G.obj.map (D.map (d ≫ g)).op (G.obj.map (toBase U).op s) = 0
  rw [restrict_global G, ← restrict_global G e, hv, map_zero]

/-- In degree zero, compactly supported étale cohomology vanishes at
all finite coefficient levels of a locally constant module sheaf when
the closure of the open in its compactification contains a boundary point. -/
theorem compactDegreeZero (boundary : ∃ x ∈ closure (Set.range j), x ∉ Set.range j)
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} R)) {P : ObjectProperty (ModuleCat.{u} R)}
    (lisse : F.IsLocallyConstantIn X.smallEtaleTopology P) :
    Subsingleton (Sheaf.H.{u} ((sheafCompose S.smallEtaleTopology
      (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})).obj ((extensionByZero j R).obj F)) 0) :=
  degreeZero_of_globalSections_isZero _ (extensionByZero_globalSections_isZero j boundary F lisse)

end DimensionGrowth.EtaleCompactSections
