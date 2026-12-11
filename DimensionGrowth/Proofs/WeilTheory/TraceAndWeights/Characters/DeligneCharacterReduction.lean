/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierCompactCharacterRetract

/-! Coefficient reduction preserves both arrows of the normalized
Artin–Schreier character retract on the small étale site. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.Deligne
open ArtinSchreierTwist
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {R T : Type} [CommRing R] [CommRing T] (h : R →+* T)
local notation "res" => ModuleCat.restrictScalars.{0} h
section Sheafify
variable {X : Scheme.{0}}
local notation "J" => X.smallEtaleTopology
local notation "PSh" r:arg => X.Etaleᵒᵖ ⥤ ModuleCat.{0} r
local notation "sh" r:arg => presheafToSheaf (J) (ModuleCat.{0} r)

/-- Sheafification of a semilinear map of coefficient presheaves. -/
def sheafifyCoefficientMap {P : PSh R} {Q : PSh T} (f : P ⟶ Q ⋙ (res)) :
    (sh R).obj P ⟶ (sheafCompose (J) (res)).obj ((sh T).obj Q) :=
  ⟨sheafifyLift (J) (f ≫ Functor.whiskerRight (toSheafify (J) Q) (res))
    ((sheafCompose (J) (res)).obj ((sh T).obj Q)).property⟩

private theorem sheafifyCoefficientMap_unit {P : PSh R} {Q : PSh T} (f : P ⟶ Q ⋙ (res)) :
    toSheafify (J) P ≫ (sheafifyCoefficientMap h f).hom =
      f ≫ Functor.whiskerRight (toSheafify (J) Q) (res) := toSheafify_sheafifyLift ..

private theorem sheafifyCoefficientMap_square {P P' : PSh R} {Q Q' : PSh T}
    (f : P ⟶ Q ⋙ (res)) (f' : P' ⟶ Q' ⋙ (res)) (a : P ⟶ P') (b : Q ⟶ Q')
    (sq : a ≫ f' = f ≫ Functor.whiskerRight b (res)) :
    (sh R).map a ≫ sheafifyCoefficientMap h f' =
      sheafifyCoefficientMap h f ≫ (sheafCompose (J) (res)).map ((sh T).map b) := by
  apply Sheaf.hom_ext
  apply sheafify_hom_ext (J) _ _ ((sheafCompose (J) (res)).obj ((sh T).obj Q')).property
  change toSheafify (J) P ≫ sheafifyMap (J) a ≫ (sheafifyCoefficientMap h f').hom =
    toSheafify (J) P ≫ (sheafifyCoefficientMap h f).hom ≫ Functor.whiskerRight (sheafifyMap (J) b) (res)
  rw [← Category.assoc,← toSheafify_naturality,Category.assoc,sheafifyCoefficientMap_unit,
    ← Category.assoc,sq,Category.assoc,← Functor.whiskerRight_comp,toSheafify_naturality,
    Functor.whiskerRight_comp,← Category.assoc,← sheafifyCoefficientMap_unit,Category.assoc]
end Sheafify

variable {k A : Type} [Field k] [Fintype k] [CommRing A] [Algebra k A] (r : A)
    (et : Algebra.Etale A (Cover k r)) (ψ : AddChar k R) (χ : AddChar k T)
    (compatible : ∀ a, h (ψ a) = χ a) (u : IsUnit (Fintype.card k : R)) (v : IsUnit (Fintype.card k : T))
local notation "J" => (Spec (.of A)).smallEtaleTopology
local notation "P" => siteObject k r et
local notation "cR" => (↑(u.unit⁻¹) : R)
local notation "cT" => (↑(v.unit⁻¹) : T)
local notation "N" => normEnd r et ψ
local notation "N'" => normEnd r et χ
local notation "f" => changeFreeSections h (P)
local notation "g" => weightedImageChange h r et ψ χ compatible
local notation "inc" => normalizedCharacterRetract r et ψ u
local notation "inc'" => normalizedCharacterRetract r et χ v

/-- The canonical reduction on the sheaf of free coefficients on the cover. -/
def changeDeckPermutationSheaf :
    permutationSheaf r et R ⟶ (sheafCompose (J) (res)).obj (permutationSheaf r et T) :=
  sheafifyCoefficientMap h (f)

theorem characterReduction_inclusion :
    (inc).i ≫ changeDeckPermutationSheaf h r et =
      changeCharacterSheaf h r et ψ χ compatible ≫ (sheafCompose (J) (res)).map (inc').i :=
  sheafifyCoefficientMap_square h (g) (f) (image.ι (N)) (image.ι (N'))
    (weightedImageChange_inclusion h r et ψ χ compatible).symm

theorem characterReduction_projection :
    (inc).r ≫ changeCharacterSheaf h r et ψ χ compatible =
      changeDeckPermutationSheaf h r et ≫ (sheafCompose (J) (res)).map (inc').r := by
  apply sheafifyCoefficientMap_square h (f) (g) ((cR) • factorThruImage (N)) ((cT) • factorThruImage (N'))
  apply (cancel_mono (Functor.whiskerRight (image.ι (N')) (res))).mp
  have projR : ((cR) • factorThruImage (N)) ≫ image.ι (N) = (cR) • (N) := by
    rw [Linear.smul_comp,image.fac]
  have projT : ((cT) • factorThruImage (N')) ≫ image.ι (N') = (cT) • (N') := by
    rw [Linear.smul_comp,image.fac]
  rw [Category.assoc,weightedImageChange_inclusion,← Category.assoc,projR,
    Category.assoc (f),← Functor.whiskerRight_comp,projT]
  exact normalizedNorm_coefficientChange r et ψ h χ compatible u v

end DimensionGrowth.Deligne
