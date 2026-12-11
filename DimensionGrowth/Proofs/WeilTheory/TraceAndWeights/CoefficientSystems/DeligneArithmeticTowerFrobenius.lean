/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CoefficientSystems.DeligneArithmeticLocalizationSpectrum
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiAdicExcision

/-! Integral coefficient towers at a finite-field point. The action on the
complex character space is induced by geometric Frobenius at every precision,
through the inverse limit and the actual character specialization. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.Deligne
open EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients BettiPhaseGraph
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k K Ω : Type} [Field k] [Fintype k] [Field K] [Field Ω] [Algebra K Ω] [IsSepClosed Ω]
  {Y : Scheme.{0}} (c : Spec (.of K) ⟶ Y) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
local notation "Λ" => Integral k
local notation "Sh" => Sheaf Y.smallEtaleTopology (ModuleCat.{0} (Λ))
local notation "P" => rationalGeometricPoint (Ω:=Ω) c

local instance stalkAdditive : ((P).sheafFiber (A:=ModuleCat (Λ))).Additive :=
  (P).sheafFiber.additive_of_preserves_binary_products

def characterTowerRealization : (ℕᵒᵖ ⥤ Sh) ⥤ ModuleCat.{0} ℂ :=
  (Functor.whiskeringRight _ _ _).obj (P).sheafFiber ⋙ lim ⋙
    ModuleCat.extendScalars (specialize k ι ψ) ⋙ ModuleCat.extendScalars ι

instance characterTowerRealization_additive : (characterTowerRealization (Ω:=Ω) c ι ψ).Additive := by
  have : (lim : (ℕᵒᵖ ⥤ ModuleCat.{0} (Λ)) ⥤ _).Additive := Functor.additive_of_preserves_binary_products _
  unfold characterTowerRealization
  infer_instance

def characterTowerAction (g : Gal(Ω/K)) :
    characterTowerRealization (Ω:=Ω) c ι ψ ⟶ characterTowerRealization (Ω:=Ω) c ι ψ :=
  Functor.whiskerRight ((Functor.whiskeringRight _ _ _).map (rationalPointAutomorphism c g).sheafFiber) _

private theorem rationalPointAut_one : rationalPointAutomorphism c (1 : Gal(Ω/K)) = 𝟙 (P) := by
  apply GrothendieckTopology.Point.hom_ext
  ext V v
  apply Over.OverMorphism.ext
  change Spec.map (𝟙 (CommRingCat.of Ω)) ≫ v.left = v.left
  rw [Spec.map_id, Category.id_comp]

private theorem rationalPointAut_mul (g h : Gal(Ω/K)) :
    rationalPointAutomorphism c (g*h) = rationalPointAutomorphism c g ≫ rationalPointAutomorphism c h := by
  apply GrothendieckTopology.Point.hom_ext
  ext V v
  apply Over.OverMorphism.ext
  let G := CommRingCat.ofHom g.toRingEquiv.toRingHom
  let H := CommRingCat.ofHom h.toRingEquiv.toRingHom
  change Spec.map (H ≫ G) ≫ v.left = Spec.map G ≫ Spec.map H ≫ v.left
  rw [Spec.map_comp, Category.assoc]

/-- The Galois action is multiplicative on the specialized inverse limit,
including nontrivial reductions between successive precisions. -/
def characterTowerRepresentation (S : ℕᵒᵖ ⥤ Sh) : Gal(Ω/K) →* Module.End ℂ ((characterTowerRealization (Ω:=Ω) c ι ψ).obj S) where
  toFun g := ((characterTowerAction c ι ψ g).app S).hom
  map_one' := by simp only [characterTowerAction,rationalPointAut_one]; simp; rfl
  map_mul' g h := by simp only [characterTowerAction,rationalPointAut_mul]; simp; rfl

/-- Exactness on the character realization follows from exactness at each
precision and finiteness of the stalks in the incoming tower. -/
theorem characterTowerRealization_exact (S : ShortComplex (ℕᵒᵖ ⥤ Sh))
    (ex : ∀ r, (S.map ((evaluation _ _).obj r)).Exact)
    [∀ r, Finite ((P).sheafFiber.obj (S.X₁.obj r) : ModuleCat (Λ))] :
    (S.map (characterTowerRealization (Ω:=Ω) c ι ψ)).Exact := by
  let W := (Functor.whiskeringRight ℕᵒᵖ _ _).obj ((P).sheafFiber (A:=ModuleCat (Λ)))
  let T := S.map W
  have hx (r) : (T.map ((evaluation _ _).obj r)).Exact := by
    exact (ex r).map (P).sheafFiber
  let : ∀ r, Finite (T.X₁.obj r) := fun r ↦ inferInstanceAs (Finite ((P).sheafFiber.obj (S.X₁.obj r) : ModuleCat (Λ)))
  let := ι.toAlgebra
  have hflat : ι.Flat := RingHom.flat_algebraMap_iff.mpr (inferInstance : Module.Flat Coeff ℂ)
  let : PreservesFiniteLimits (ModuleCat.extendScalars.{0,0,0} ι) := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hflat
  exact (specialize_map_exact k ι ψ _ (finiteTower_exact T hx)).map (ModuleCat.extendScalars ι)

variable [Fintype K] [Algebra.IsAlgebraic K Ω]

/-- The Frobenius acting after taking the inverse limit, the additive character
and the complex embedding is induced by the actual automorphism of the point. -/
def characterTowerFrobenius : characterTowerRealization (Ω:=Ω) c ι ψ ⟶ characterTowerRealization (Ω:=Ω) c ι ψ :=
  characterTowerAction c ι ψ (FiniteField.frobeniusAlgEquivOfAlgebraic K Ω)⁻¹

theorem characterTowerFrobenius_extension (S : ℕᵒᵖ ⥤ Sh) (E : Type) [Field E] [Fintype E]
    [Algebra K E] [Algebra E Ω] [IsScalarTower K E Ω] [Algebra.IsAlgebraic E Ω] :
    ((characterTowerAction c ι ψ ((AlgEquiv.restrictScalarsHom K) (FiniteField.frobeniusAlgEquivOfAlgebraic E Ω)⁻¹)).app S).hom =
      ((characterTowerFrobenius (Ω:=Ω) c ι ψ).app S).hom ^ Module.finrank K E := by
  change (characterTowerRepresentation c ι ψ S) _ = (characterTowerRepresentation c ι ψ S) _ ^ _
  rw [AffineEtaleStalk.geometricFrobenius_restrict (K:=K) (Ω:=Ω) E, map_pow]

end DimensionGrowth.Deligne
