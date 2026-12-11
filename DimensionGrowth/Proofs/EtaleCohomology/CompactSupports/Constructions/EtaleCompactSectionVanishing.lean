/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleBoundaryNeighbourhoods
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.LocallyConstantDenseSections
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt

/-! Degree-zero étale vanishing from local constancy on a non-proper
open and zero geometric stalks on its boundary. -/

@[expose] public noncomputable section

universe u
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

namespace DimensionGrowth.EtaleCompactSections

variable {S : Scheme.{u}} {R : Type u} [Ring R]

theorem covering_iff {V : S.Etale} (D : Sieve V) : D ∈ S.smallEtaleTopology V ↔
    ∀ v : V.left, ∃ (W : S.Etale) (g : W ⟶ V) (w : W.left), D g ∧ g.left w = v := by
  obtain ⟨I,W,g,rfl⟩ := D.exists_eq_ofArrows
  rw [Scheme.ofArrows_mem_smallEtaleTopology_iff, Set.eq_univ_iff_forall]
  simp only [Set.mem_iUnion, Set.mem_range, Sieve.mem_ofArrows_iff]
  refine forall_congr' fun v ↦ ⟨fun ⟨i,w,hw⟩ ↦ ⟨_,g i,w,⟨i,𝟙 _,by simp⟩,hw⟩,?_⟩
  rintro ⟨_,_,z,⟨i,a,rfl⟩,rfl⟩
  exact ⟨i,a.left z,(Scheme.Hom.comp_apply a.left (g i).left z).symm⟩

theorem bot_not_cover_iff (W : S.Etale) : ⊥ ∉ S.smallEtaleTopology W ↔ Nonempty W.left := by
  rw [covering_iff]
  classical
  simp

theorem restrict_global (F : Sheaf S.smallEtaleTopology (ModuleCat.{u} R))
    {V W : S.Etale} (h : W ⟶ V) (s : F.obj.obj (op (baseObject S))) :
    F.obj.map h.op (F.obj.map (toBase V).op s) = F.obj.map (toBase W).op s := by
  rw [← Functor.map_comp_apply, ← op_comp, eq_toBase (h ≫ toBase V)]

/-- If a global section vanishes on one nonempty étale neighbourhood of
an irreducible ambient scheme, its restriction to an object where the
sheaf is locally constant vanishes. -/
theorem restrict_eq_zero_of_neighbourhood [PreirreducibleSpace S]
    (F : Sheaf S.smallEtaleTopology (ModuleCat.{u} R)) {P : ObjectProperty (ModuleCat.{u} R)}
    (U : S.Etale) (hU : F.locallyConstantSieve P U ∈ S.smallEtaleTopology U)
    (s : F.obj.obj (op (baseObject S))) {V : S.Etale} [Nonempty V.left]
    (hv : F.obj.map (toBase V).op s = 0) : F.obj.map (toBase U).op s = 0 := by
  apply section_eq_zero_of_dense_on F hU
  intro W g hW
  let :=  (bot_not_cover_iff W).mp hW
  let b := pullback.fst W.hom V.hom
  let a := pullback.snd W.hom V.hom
  let Z : S.Etale := Scheme.Etale.mk (b ≫ W.hom)
  let d : Z ⟶ W := MorphismProperty.Over.homMk b rfl
  let e : Z ⟶ V := MorphismProperty.Over.homMk a (pullback.condition.symm)
  refine ⟨Z,d,(bot_not_cover_iff Z).mpr (nonempty_fiberProduct (S := S) (V := W.left) (W := V.left) W.hom V.hom),?_⟩
  rw [restrict_global F (d ≫ g), ← restrict_global F e, hv, map_zero]

/-- A global section is zero if it vanishes on `U` and all geometric
stalks of the sheaf outside the image of `U` are zero. -/
theorem eq_zero_of_restrict_of_boundary (F : Sheaf S.smallEtaleTopology (ModuleCat.{u} R))
    (U : S.Etale) (s : F.obj.obj (op (baseObject S))) (hs : F.obj.map (toBase U).op s = 0)
    (outside : ∀ x : S, x ∉ Set.range U.hom → IsZero ((Scheme.pointSmallEtale
      (geometricPoint x)).sheafFiber.obj F)) : s = 0 := by
  let D := Presheaf.equalizerSieve (F := F.obj) s 0
  apply F.isSeparated (baseObject S) D _ s 0 (fun _ _ hf ↦ hf)
  apply (covering_iff D).mpr
  intro y
  by_cases hy : y ∈ Set.range U.hom
  · obtain ⟨u, hu⟩ := hy
    exact ⟨U,toBase U,u,by simpa [D,Presheaf.equalizerSieve] using hs,hu⟩
  · obtain ⟨W,w,hw,hwz⟩ := exists_zero_neighbourhood F (geometricPoint y) (outside y hy) s
    exact ⟨W,toBase W,w,by simpa [D,Presheaf.equalizerSieve] using hwz,
      hw.trans (geometricPoint_image y)⟩

/-- Global sections vanish when a sheaf is locally constant on an
étale open, all boundary stalks vanish, and the boundary is nonempty. -/
theorem globalSections_isZero [PreirreducibleSpace S]
    (F : Sheaf S.smallEtaleTopology (ModuleCat.{u} R)) {P : ObjectProperty (ModuleCat.{u} R)}
    (U : S.Etale) (hU : F.locallyConstantSieve P U ∈ S.smallEtaleTopology U)
    (nonproper : ∃ x : S, x ∉ Set.range U.hom)
    (outside : ∀ x : S, x ∉ Set.range U.hom → IsZero ((Scheme.pointSmallEtale
      (geometricPoint x)).sheafFiber.obj F)) : IsZero (F.obj.obj (op (baseObject S))) := by
  apply ModuleCat.isZero_iff_subsingleton.mpr
  apply subsingleton_of_forall_eq 0
  intro s
  obtain ⟨x,hx⟩ := nonproper
  obtain ⟨V,v,_,hv⟩ := exists_zero_neighbourhood F (geometricPoint x) (outside x hx) s
  let : Nonempty V.left := ⟨v⟩
  exact eq_zero_of_restrict_of_boundary F U s (restrict_eq_zero_of_neighbourhood F U hU s hv) outside

/-- Forgetting module scalars preserves the sheaf condition even when the
small étale site lives in a larger universe than the coefficients. -/
instance underlyingAbelianSheafCompose :
    S.smallEtaleTopology.HasSheafCompose (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}) where
  isSheaf P hP := by
    rw [Presheaf.isSheaf_iff_isLimit] at hP ⊢
    refine fun X D hD ↦ (hP D hD).map fun hc ↦ ?_
    apply isLimitOfReflects (forget AddCommGrpCat.{u})
    exact isLimitOfPreserves (forget (ModuleCat.{u} R)) hc

/-- Mathlib's `Ext⁰` on the underlying abelian sheaf vanishes whenever
the module of global sections does. -/
theorem degreeZero_of_globalSections_isZero
    (F : Sheaf S.smallEtaleTopology (ModuleCat.{u} R)) (hF : IsZero (F.obj.obj (op (baseObject S)))) :
    Subsingleton (Sheaf.H.{u} ((sheafCompose S.smallEtaleTopology
      (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})).obj F) 0) := by
  let T : IsTerminal (baseObject S) := IsTerminal.ofUniqueHom (fun W ↦ toBase W) (fun _ f ↦ eq_toBase f)
  let e := Sheaf.H.equiv₀.{u,u} ((sheafCompose S.smallEtaleTopology
      (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})).obj F) T
  have h := ModuleCat.subsingleton_of_isZero hF
  exact ⟨fun x y ↦ e.injective (h.elim (e x) (e y))⟩

end DimensionGrowth.EtaleCompactSections
