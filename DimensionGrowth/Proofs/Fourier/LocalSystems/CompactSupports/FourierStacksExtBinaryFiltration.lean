/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierStacksExtComparison
public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.Cohomology.EllipticPencilCompactBoundaryPullback
public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleCoefficientEpimorphisms
public import DimensionGrowth.Proofs.EtaleCohomology.CompactSupports.Constructions.EtaleCompactBaseChange
public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.FiniteCoefficientExactSequence
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierSheafBaseChange

/-! The regular character on any affine phase chart has a short exact
binary coefficient filtration on each actual compactification. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth
open EtaleCompactSections EtaleLinearHom ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k A : Type} [Field k] [Fintype k] [CommRing A] [Nontrivial A] [Algebra k A] (r : A)
    {X : Scheme.{0}} (j : Spec (.of A) ⟶ X) [IsOpenImmersion j]
local notation "et" => (finiteEtale_fibre k A r).1
local notation "G" n:arg => (extensionByZero j (Level k n)).obj (levelSheaf r et n)
local notation "Λ" => Integral k

/-- The extended regular coefficient sheaf on the model, as a sheaf over
the common integral group ring. -/
abbrev fourierRegularIntegralSheaf (n : ℕ) :=
  (restrictCoeff X (modPow k n)).obj (G n)

local notation "F" n:arg => fourierRegularIntegralSheaf (k := k) r j n
local notation "P" => geometricStalks X (Λ)

private def reduction {m n : ℕ} (h : m ≤ n) : F n ⟶ F m :=
  restrictTriangleMap (reduce k h)
    (extendCoefficientMap j _ (changeCharacterSheaf (reduce k h) r et _ _ (change_universal k _)))
    (modPow k n) (modPow k m) (reduce_comp_modPow k h)

private theorem reductionEpi {m n : ℕ} (h : m ≤ n) : Epi (reduction (k := k) r j h) := by
  let v := extendCoefficientMap j (reduce k h)
    (changeCharacterSheaf (reduce k h) r et _ _ (change_universal k _))
  have : Epi v := quotientSheafMap_epi _ (reduce_surjective k h) v
  exact restrictTriangleMap_epi _ v _ _ _

private theorem pointCoordinates {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (p : Spec (.of Ω) ⟶ Spec (.of A)) (n : ℕ) :
    Nonempty (((Scheme.pointSmallEtale p).sheafFiber (A := ModuleCat (Level k n))).obj (levelSheaf r et n) ≃+
      (Multiplicative k → ZMod (2^n))) := by
  obtain ⟨a,rfl⟩ := Spec.map_surjective p
  let f : A →+* Ω := a.hom
  let := (f.comp (algebraMap k A)).toAlgebra
  let b (x : k) : f (algebraMap k A x) = algebraMap k Ω x := rfl
  obtain ⟨z,hz⟩ := exists_root k Ω (f r)
  let t : Fibre k (f r) := ⟨z,hz⟩
  exact ⟨(characterStalkEvaluation r et (universal k (ZMod (2^n))) f b t).toAddEquiv.trans
    (MonoidAlgebra.coeffAddEquiv.trans
      (Finsupp.linearEquivFunOnFinite (ZMod (2^n)) (ZMod (2^n)) (Multiplicative k)).toAddEquiv)⟩

private theorem stalkCoordinates (x : X) :
    ∃ (ι : Type) (_ : Finite ι), ∀ n, Nonempty ((P x).obj (F n) ≃+ (ι → ZMod (2^n))) := by
  let s := geometricPoint x
  let Φ := Scheme.pointSmallEtale s
  by_cases inside : s default ∈ Set.range j
  · let p := liftPointToOpen j s inside
    refine ⟨Multiplicative k,inferInstance,fun n ↦ ?_⟩
    let restriction := (Φ.sheafFiberCompIso (ModuleCat.restrictScalars.{0} (modPow k n))).app (G n)
    let interior := pointStalkOfEq (liftPointToOpen_fac j s inside).symm (G n) ≪≫
      (extensionByZero_interiorStalk j p).app (levelSheaf r et n)
    exact ⟨restriction.toLinearEquiv.toAddEquiv.trans
      (interior.toLinearEquiv.toAddEquiv.trans (pointCoordinates (k := k) r p n).some)⟩
  · refine ⟨PEmpty,inferInstance,fun n ↦ ?_⟩
    let restriction := (Φ.sheafFiberCompIso (ModuleCat.restrictScalars.{0} (modPow k n))).app (G n)
    have zero := ModuleCat.isZero_iff_subsingleton.mp (extensionByZero_geometricBoundary j (levelSheaf r et n) s inside)
    have : Subsingleton ↑((Φ.sheafFiber ⋙ ModuleCat.restrictScalars (modPow k n)).obj (G n)) := zero
    have : Subsingleton ((P x).obj (F n)) := restriction.toLinearEquiv.injective.subsingleton
    exact ⟨(LinearEquiv.ofSubsingleton (R := ℤ) _ _).toAddEquiv⟩

/-- At precision n+1 the kernel of reduction to precision n is the
mod-two sheaf, on the whole compactification including its boundary. -/
theorem fourierRegularIntegralSheaf_shortExact (n : ℕ) :
    ∃ (i : F 1 ⟶ F (n+1)) (v : F (n+1) ⟶ F n) (z : i ≫ v = 0),
      (ShortComplex.mk i v z).ShortExact := by
  let q := reduction (k := k) r j (show 1 ≤ n+1 by omega)
  let v := reduction (k := k) r j n.le_succ
  have : Epi q := reductionEpi r j _
  have : Epi v := reductionEpi r j _
  have : ∀ x, (P x).Additive := fun x ↦ (P x).additive_of_preserves_binary_products
  obtain ⟨i,z,_,h⟩ := FiniteCoefficientQuotients.exists_shortExact_of_reductions (P)
    geometricStalks_conservative q v (2^n) 2
    (fun x ↦ (ModuleCat.epi_iff_surjective _).mp (inferInstanceAs (Epi ((P x).map q))))
    (fun x ↦ (ModuleCat.epi_iff_surjective _).mp (inferInstanceAs (Epi ((P x).map v)))) (by
      intro x
      obtain ⟨ι,fin,coord⟩ := stalkCoordinates (k := k) r j x
      refine ⟨ι,fin,?_,?_,coord n⟩
      · convert coord 1 using 4
      · convert coord (n+1) using 4
        rw [pow_succ])
  exact ⟨i,v,z,h⟩

end DimensionGrowth
