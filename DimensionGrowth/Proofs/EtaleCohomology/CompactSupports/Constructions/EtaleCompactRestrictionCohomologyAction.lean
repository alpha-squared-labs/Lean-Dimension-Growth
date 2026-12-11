/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.CompactSupports.Constructions.EtaleCompactScalarRestrictionAction

/-! Equivariance after scalar restriction on the ordinary compact
cohomology of a chosen geometric compactification. -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry
namespace DimensionGrowth.EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false


variable {U X : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j]
variable {n : ℕ} {B : Type} [CommRing B] (h : ZMod n →+* B)
local notation "E" => extensionByZero j (ZMod n)
local notation "D" => extensionByZero j B
local notation "rU" => sheafCompose U.smallEtaleTopology (ModuleCat.restrictScalars.{0} h)
local notation "rX" => sheafCompose X.smallEtaleTopology (ModuleCat.restrictScalars.{0} h)
local notation "H" i:arg => sheafCompose X.smallEtaleTopology (forget₂ (ModuleCat.{0} (ZMod n)) AddCommGrpCat.{0}) ⋙
  Sheaf.functorH.{0} _ i
variable {Y : EtaleLinearHom.ModSheaf U (ZMod n)} {G : EtaleLinearHom.ModSheaf U B}

/-- The underlying group of compact cohomology over the larger ring,
identified with ordinary compact cohomology of its restriction. -/
def compactRestrictionCohomologyEquiv (u : Y ≅ (rU).obj G) (i : ℕ) :
    moduleCohomology ((D).obj G) i ≃+ compactCohomology j Y i := by
  exact (((H i).mapIso (extendRestrictionIso j h u).symm).addCommGroupIsoToAddEquiv)

/-- A coefficient endomorphism equal, after restriction, to scalar
multiplication acts by that scalar on the original cohomology module. -/
theorem compactRestrictionCohomologyEquiv_scalar (u : Y ≅ (rU).obj G) (i : ℕ) (p : Y ⟶ Y) (s : B)
    (comm : p ≫ u.hom = u.hom ≫ (rU).map (s • 𝟙 G)) (x : moduleCohomology ((D).obj G) i) :
    compactRestrictionCohomologyEquiv j h u i (s • x) =
      (H i).map ((E).map p) (compactRestrictionCohomologyEquiv j h u i x) := by
  let w := extendRestrictionIso j h u
  have eq : (E).map p ≫ w.hom = w.hom ≫ (rX).map (s • 𝟙 ((D).obj G)) :=
    extendRestriction_scalar j h u p s comm
  have move : (rX).map (s • 𝟙 ((D).obj G)) ≫ w.inv = w.inv ≫ (E).map p := by
    apply (cancel_mono w.hom).mp
    rw [Category.assoc,Iso.inv_hom_id,Category.comp_id,Category.assoc,eq,Iso.inv_hom_id_assoc]
  have scalar : (H i).map ((rX).map (s • 𝟙 ((D).obj G))) x = s • x := by
    change Sheaf.H.map _ i x = Sheaf.H.map (coefficientEnd ((D).obj G) s).asHom i x
    apply congrArg (fun f : underlyingAbelian ((D).obj G) ⟶ underlyingAbelian ((D).obj G) ↦ Sheaf.H.map f i x)
    apply Sheaf.hom_ext
    ext W y
    rfl
  have moveH := (H i).congr_map move
  rw [(H i).map_comp,(H i).map_comp] at moveH
  have apply_eq := ConcreteCategory.congr_hom moveH x
  change (H i).map w.inv ((H i).map ((rX).map (s • 𝟙 ((D).obj G))) x) =
    (H i).map ((E).map p) ((H i).map w.inv x) at apply_eq
  change (H i).map w.inv (s • x) = (H i).map ((E).map p) ((H i).map w.inv x)
  exact (congrArg ((H i).map w.inv) scalar.symm).trans apply_eq

end DimensionGrowth.EtaleCompactSections
