/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierFixedBoundaryEigenspaces
import all DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierFixedBoundaryEigenspaces
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierGeneratorShapiroDeck
import all DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierBoundaryEquivariance
import all DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleAutomorphismCohomology

/-! The action on compact cohomology of an automorphism preserving the open
inherits its geometric period, for any permutation of the punctures. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.Fourier
open EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "Ab" => AddCommGrpCat.{0}
local notation "Z" => AddCommGrpCat.of (ULift.{0} ℤ)
variable {V X : Scheme.{0}}
local notation "J" => X.smallEtaleTopology
local notation "res" a:arg => isoRestriction a Ab
local notation "c" a:arg => isoRestrictionConstant a Ab Z
local notation "src" => (constantSheaf (J) Ab).obj Z
local notation "unit" => toSheafify (J) ((Functor.const X.Etaleᵒᵖ).obj Z)

private theorem deckConstantSection (a : X ≅ X) (U : X.Etaleᵒᵖ) :
    (unit).app U ≫ (c a).hom.app U = (unit).app ((openSite a.hom).op.obj U) :=
  NatTrans.congr_app (toSheafify_sheafifyLift _ _ _) U

private def deckIsoComp (a b t : X ≅ X) (w : t.hom = b.hom ≫ a.hom) :
    res a ⋙ res b ≅ res t :=
  Functor.sheafPushforwardContinuousComp' (F := openSite b.hom) (G := openSite a.hom) (FG := openSite t.hom) (MorphismProperty.Over.mapComp (P := @Etale) ⊤
    (inferInstance : Etale b.hom) (inferInstance : Etale a.hom) t.hom w).symm Ab (J) (J) (J)

private theorem deckConstantComp (a b t : X ≅ X) (w : t.hom = b.hom ≫ a.hom) :
    (c b ≫ (res b).map (c a)) ≫ (deckIsoComp a b t w).hom.app (src) = c t := by
  apply Sheaf.hom_ext
  apply sheafify_hom_ext (J) _ _ ((res t).obj (src)).property
  ext U : 2
  change (unit).app U ≫ ((c b).hom.app U ≫ (c a).hom.app _) ≫ _ = (unit).app U ≫ _
  rw [←Category.assoc,←Category.assoc,deckConstantSection,deckConstantSection,deckConstantSection]
  simp only [deckIsoComp,Functor.sheafPushforwardContinuousComp'_hom_app_hom_app]
  apply toSheafify_app_const_comp_map

private def deckIsoId (a : X ≅ X) (h : a.hom = 𝟙 X) : res a ≅ 𝟭 _ :=
  Functor.sheafPushforwardContinuousId' (F'' := openSite a.hom) (MorphismProperty.Over.mapId (P := @Etale) ⊤ X a.hom h) Ab (J)

private theorem deckConstantId (a : X ≅ X) (h : a.hom = 𝟙 X) :
    c a ≫ (deckIsoId a h).hom.app (src) = 𝟙 _ := by
  apply Sheaf.hom_ext
  apply sheafify_hom_ext (J) _ _ (src).property
  ext U : 2
  change (unit).app U ≫ (c a).hom.app U ≫ _ = (unit).app U ≫ 𝟙 _
  rw [←Category.assoc,deckConstantSection,Category.comp_id]
  simp only [deckIsoId,Functor.sheafPushforwardContinuousId'_hom_app_hom_app]
  apply toSheafify_app_const_comp_map

variable (j : V ⟶ X) [IsOpenImmersion j]
local notation "F" => compactAbelianSheaf j (constantModTwoModule V)
local notation "D" a:arg h:arg => compactBinaryDeckEnd j a h
local notation "E" a:arg h:arg => ShortComplex.π₁.mapIso (compactConstantLocalizationAutomorphism j a h)
private def openBinaryDeckIso (a : X ≅ X) (ha : ∀ x, x ∈ Set.range j ↔ a.hom x ∈ Set.range j) :
    (res a).obj (F) ≅ (F) := E a ha

private theorem compactBinaryComp (a b t : X ≅ X) (w : t.hom = b.hom ≫ a.hom)
    (ha : ∀ x, x ∈ Set.range j ↔ a.hom x ∈ Set.range j)
    (hb : ∀ x, x ∈ Set.range j ↔ b.hom x ∈ Set.range j)
    (ht : ∀ x, x ∈ Set.range j ↔ t.hom x ∈ Set.range j) :
    D b hb * D a ha = D t ht := by
  let e := deckIsoComp a b t w
  let v := (e.app (F)).symm ≪≫ (res b).mapIso (openBinaryDeckIso j a ha) ≪≫ (openBinaryDeckIso j b hb)
  have eq := compactBinaryDeckIso_hom j t ht v
  ext1 x
  let z : Sheaf.H.{0} (F) 1 := x
  change Sheaf.H.map.{0,0,0,1} (openBinaryDeckIso j b hb).hom 1 (Sheaf.H.pullback.{0,0,0,0,1,0,1} (res b) (c b) _ 1
    (Sheaf.H.map.{0,0,0,1} (openBinaryDeckIso j a ha).hom 1 (Sheaf.H.pullback.{0,0,0,0,1,0,1} (res a) (c a) (F) 1 z))) =
    Sheaf.H.map.{0,0,0,1} (openBinaryDeckIso j t ht).hom 1 (Sheaf.H.pullback.{0,0,0,0,1,0,1} (res t) (c t) (F) 1 z)
  rw [Sheaf.H.pullback_naturality,←Sheaf.H.map_comp_apply,←Sheaf.H.pullback_comp_apply]
  have mid : (res b).map (openBinaryDeckIso j a ha).hom ≫ (openBinaryDeckIso j b hb).hom = e.hom.app (F) ≫ (openBinaryDeckIso j t ht).hom := by
    rw [show (openBinaryDeckIso j t ht).hom = v.hom from eq.symm]
    simp [v]
  rw [mid,Sheaf.H.map_comp_apply]
  apply congrArg (Sheaf.H.map.{0,0,0,1} (openBinaryDeckIso j t ht).hom 1)
  have comp := Sheaf.H.map_app_pullback.{0,0,0,0,1,0,1} (res a ⋙ res b) (c b ≫ (res b).map (c a)) e.hom (G := (F)) (n := 1) z
  rw [show (c b ≫ (res b).map (c a)) ≫ e.hom.app (src) = c t from deckConstantComp a b t w] at comp
  exact comp

private theorem compactBinaryId (a : X ≅ X) (h : a.hom = 𝟙 X)
    (ha : ∀ x, x ∈ Set.range j ↔ a.hom x ∈ Set.range j) : D a ha = 1 := by
  let e := deckIsoId a h
  have eq := compactBinaryDeckIso_hom j a ha (e.app (F))
  ext1 x
  let z : Sheaf.H.{0} (F) 1 := x
  change Sheaf.H.map.{0,0,0,1} (openBinaryDeckIso j a ha).hom 1 (Sheaf.H.pullback.{0,0,0,0,1,0,1} (res a) (c a) (F) 1 z) = z
  rw [show (openBinaryDeckIso j a ha).hom = e.hom.app (F) from eq.symm]
  have id := Sheaf.H.map_app_pullback.{0,0,0,0,1,0,1} (res a) (c a) e.hom (G := (F)) (n := 1) z
  rw [show c a ≫ e.hom.app (src) = 𝟙 _ from deckConstantId a h] at id
  exact id.trans (Sheaf.H.pullback_id_apply _ _ _)

/-- A finite-order geometric automorphism preserving the open has the
same period bound on its actual binary compact first cohomology. -/
theorem compactBinaryDeckEnd_pow (b : X ≅ X)
    (hb : ∀ x, x ∈ Set.range j ↔ b.hom x ∈ Set.range j) {m : ℕ}
    (period : (CategoryTheory.End.of b.hom)^m = 1) : (D b hb)^m = 1 := by
  let t (n : ℕ) : X ≅ X := ((Aut.of b)^n).asIso
  have zero : (t 0).hom = 𝟙 X := rfl
  have succ (n : ℕ) : (t (n+1)).hom = (t n).hom ≫ b.hom := by dsimp only [t]; rw [pow_succ']; rfl
  have stable (n : ℕ) (x : X) : x ∈ Set.range j ↔ (t n).hom x ∈ Set.range j := by
    induction n with
    | zero => rfl
    | succ n ih => rw [succ]; exact ih.trans (hb _)
  have iter (n : ℕ) : (D b hb)^n = D (t n) (stable n) := by
    induction n with
    | zero => exact (compactBinaryId j (t 0) zero (stable 0)).symm
    | succ n ih => rw [pow_succ,ih,compactBinaryComp j b (t n) (t (n+1)) (succ n) hb (stable n) (stable (n+1))]
  have pt : (t m).hom = 𝟙 X := by
    change (Aut.toEnd ((Aut.of b)^m)).asHom = _
    rw [map_pow]
    exact congrArg CategoryTheory.End.asHom period
  exact (iter m).trans (compactBinaryId j (t m) pt (stable m))
end DimensionGrowth.Fourier
