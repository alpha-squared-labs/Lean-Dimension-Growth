/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.CompactSupports.Constructions.EtaleCompactCoefficientTower

/-! The compactly supported cohomology groups of the finite module
sheaves carry their coefficient action in all degrees. A semilinear
map of the given sheaves acts semilinearly on those same groups. -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
namespace DimensionGrowth.EtaleCompactSections

variable {S : Scheme.{0}} {R L : Type} [CommRing R] [CommRing L]
  (G : Sheaf S.smallEtaleTopology (ModuleCat.{0} R))

abbrev underlyingAbelian {A : Type} [CommRing A] (F : Sheaf S.smallEtaleTopology (ModuleCat.{0} A)) :=
  (sheafCompose S.smallEtaleTopology (forget₂ (ModuleCat.{0} A) AddCommGrpCat.{0})).obj F

/-- Multiplication by a coefficient on the underlying abelian sheaf. -/
def coefficientEnd : R →+* CategoryTheory.End (underlyingAbelian G) where
  toFun a := .of ⟨{
    app := fun U ↦ AddCommGrpCat.ofHom (Module.toAddMonoidEnd R (G.obj.obj U) a)
    naturality := fun {U V} f ↦ AddCommGrpCat.ext fun x ↦ ((G.obj.map f).hom.map_smul a x).symm }⟩
  map_one' := by
    apply CategoryTheory.End.ext
    apply Sheaf.hom_ext
    ext U x
    exact one_smul R (show G.obj.obj U from x)
  map_mul' a b := by
    apply CategoryTheory.End.ext
    apply Sheaf.hom_ext
    ext U x
    exact mul_smul a b (show G.obj.obj U from x)
  map_zero' := by
    apply CategoryTheory.End.ext
    apply Sheaf.hom_ext
    ext U x
    exact zero_smul R (show G.obj.obj U from x)
  map_add' a b := by
    apply CategoryTheory.End.ext
    apply Sheaf.hom_ext
    ext U x
    exact add_smul a b (show G.obj.obj U from x)

/-- The action of the coefficient ring on the actual Ext cohomology. -/
def cohomologyScalars (n : ℕ) : R →+* AddMonoid.End (Sheaf.H.{0} (underlyingAbelian G) n) where
  toFun a := Sheaf.H.map (coefficientEnd G a).asHom n
  map_one' := AddMonoidHom.ext fun x ↦ by
    rw [(coefficientEnd G).map_one]
    exact Sheaf.H.map_id_apply x
  map_mul' a b := AddMonoidHom.ext fun x ↦ by
    rw [(coefficientEnd G).map_mul]
    exact Sheaf.H.map_comp_apply _ _ x
  map_zero' := AddMonoidHom.ext fun x ↦ by
    rw [(coefficientEnd G).map_zero]
    exact ConcreteCategory.congr_hom ((Sheaf.functorH.{0} S.smallEtaleTopology n).map_zero _ _) x
  map_add' a b := AddMonoidHom.ext fun x ↦ by
    rw [(coefficientEnd G).map_add]
    exact Sheaf.H.map_add_apply _ _ x

def moduleCohomology (n : ℕ) : ModuleCat.{0} R :=
  letI := Module.compHom (Sheaf.H.{0} (underlyingAbelian G) n) (cohomologyScalars G n)
  ModuleCat.of R (Sheaf.H.{0} (underlyingAbelian G) n)

variable {G} (h : R →+* L) {G' : Sheaf S.smallEtaleTopology (ModuleCat.{0} L)}
  (v : G ⟶ (sheafCompose S.smallEtaleTopology (ModuleCat.restrictScalars.{0} h)).obj G')

abbrev underlyingCoefficientMap : underlyingAbelian G ⟶ underlyingAbelian G' :=
  (sheafCompose S.smallEtaleTopology (forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0})).map v

theorem coefficientEnd_naturality (a : R) :
    (coefficientEnd G a).asHom ≫ underlyingCoefficientMap h v =
      underlyingCoefficientMap h v ≫ (coefficientEnd G' (h a)).asHom := by
  apply Sheaf.hom_ext
  ext U x
  exact (v.hom.app U).hom.map_smul a x

/-- The cohomology map on underlying abelian sheaves with its full
semilinear structure, also for a quotient coefficient homomorphism. -/
def moduleCohomologyMap (n : ℕ) : moduleCohomology G n →ₛₗ[h] moduleCohomology G' n where
  __ := Sheaf.H.map (underlyingCoefficientMap h v) n
  map_smul' a x :=
    (Sheaf.H.map_comp_apply (coefficientEnd G a).asHom (underlyingCoefficientMap h v) x).symm.trans
      ((congrArg (fun q ↦ Sheaf.H.map q n x) (coefficientEnd_naturality h v a)).trans
        (Sheaf.H.map_comp_apply (underlyingCoefficientMap h v) (coefficientEnd G' (h a)).asHom x))

end DimensionGrowth.EtaleCompactSections
