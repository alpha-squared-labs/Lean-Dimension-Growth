/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierIntegralLevelDiagram

/-! Extension by zero commutes with restriction to the common integral
coefficient ring, compatibly with semilinear changes of coefficient level. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth
open EtaleCompactSections EtaleLinearHom ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {U X : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j]
    {B R S : Type} [CommRing B] [CommRing R] [CommRing S]

private abbrev cmp (h : B →+* R) (F : ModSheaf U R) :
    (extensionByZero j B).obj ((restrictCoeff U h).obj F) ⟶ (restrictCoeff X h).obj ((extensionByZero j R).obj F) :=
  extendCoefficientMap j h (𝟙 _)

private theorem unit_cmp (h : B →+* R) (F : ModSheaf U R) :
    (extensionByZeroAdjunction j).homEquiv _ _ (cmp j h F) =
      (restrictCoeff U h).map ((extensionByZeroAdjunction j).unit.app F) := by
  unfold cmp extendCoefficientMap
  rw [Equiv.apply_symm_apply,Category.id_comp]

private theorem cmp_isIso (h : B →+* R) (F : ModSheaf U R) : IsIso (cmp j h F) := by
  let D := (extensionByZero j R).obj F
  have unit := localizationUnitIso j F
  have counit := extensionByZeroCounit_isIso_of_boundary j ((restrictCoeff X h).obj D) (by
    intro x hx
    let Φ := Scheme.pointSmallEtale (geometricPoint x)
    let e := (Φ.sheafFiberCompIso (ModuleCat.restrictScalars.{0} h)).app D
    exact ((ModuleCat.restrictScalars h).map_isZero (extensionByZero_boundary j F x hx)).of_iso e)
  unfold cmp extendCoefficientMap
  rw [Category.id_comp,Adjunction.homEquiv_counit]
  infer_instance

/-- The canonical comparison is induced by the identity of the restricted
sheaf on the interior. Its boundary stalks vanish on both sides. -/
def fourierCompactRestrictionIso (h : B →+* R) (F : ModSheaf U R) :
    (extensionByZero j B).obj ((restrictCoeff U h).obj F) ≅ (restrictCoeff X h).obj ((extensionByZero j R).obj F) := by
  have := cmp_isIso j h F
  exact asIso (cmp j h F)

/-- Naturality of the compact restriction isomorphism for a semilinear
transition between two coefficient rings over the same integral ring. -/
theorem fourierCompactRestrictionIso_transition (s : R →+* S) {F : ModSheaf U R} {G : ModSheaf U S}
    (v : F ⟶ (restrictCoeff U s).obj G) (a : B →+* R) (b : B →+* S) (triangle : s.comp a = b) :
    (extensionByZero j B).map (restrictTriangleMap s v a b triangle) ≫ (fourierCompactRestrictionIso j b G).hom =
      (fourierCompactRestrictionIso j a F).hom ≫ restrictTriangleMap s (extendCoefficientMap j s v) a b triangle := by
  let adj := extensionByZeroAdjunction (R := B) j
  apply (adj.homEquiv _ _).injective
  rw [adj.homEquiv_naturality_left,adj.homEquiv_naturality_right]
  change restrictTriangleMap s v a b triangle ≫ (extensionByZeroAdjunction j).homEquiv _ _ (cmp j b G) =
    (extensionByZeroAdjunction j).homEquiv _ _ (cmp j a F) ≫ _
  rw [unit_cmp,unit_cmp]
  have e := ((extensionByZeroAdjunction (R := R) j).homEquiv F
    ((restrictCoeff X s).obj ((extensionByZero j S).obj G))).apply_symm_apply
    (v ≫ (restrictCoeff U s).map ((extensionByZeroAdjunction j).unit.app G))
  rw [Adjunction.homEquiv_unit] at e
  apply Sheaf.hom_ext
  ext W x
  exact (congrArg (fun m ↦ m.hom.app W x) e).symm

end DimensionGrowth
