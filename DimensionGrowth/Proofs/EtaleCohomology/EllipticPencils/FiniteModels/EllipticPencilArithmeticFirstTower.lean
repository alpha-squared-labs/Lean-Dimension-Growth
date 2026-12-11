/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.FiniteModels.EllipticPencilArithmeticModTwo
import all DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.Cohomology.EllipticPencilCompactFiltration

/-! Multiplication by two between adjacent precisions in the arithmetic
compact coefficient tower, and its injection on first cohomology. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.FixedSquareEllipticOpen
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open EtaleLinearHom EtaleCompactSections ArtinSchreierTwist.FiniteCoefficients

section Coefficients
variable {k K : Type} [Field k] [Fintype k] [Field K] [Algebra k K]
  [NeZero (2:K)] [NeZero (3:K)] (m d e : K)
  (C : TauCeti.Compactification (parameterStructure (fixedSquareDiscriminant m d e)))
local notation "F" n => compactIntegralSheaf (k := k) m d e C n
local notation "P" => geometricStalks C.Xbar (Integral k)

/-- Reduction from precision n+1 to one has kernel the precision-n sheaf,
embedded by the descent of multiplication by two. -/
theorem compactCoefficient_double_shortExact (n : ℕ) :
    ∃ (i : (F n) ⟶ (F (n+1))) (z : i ≫ compactReductionToTwo m d e C n = 0),
      compactIntegralSheafStep m d e C n ≫ i = (2 : ℕ) • 𝟙 (F (n+1)) ∧
      i ≫ compactIntegralSheafStep m d e C n = (2 : ℕ) • 𝟙 (F n) ∧
      (ShortComplex.mk i (compactReductionToTwo m d e C n) z).ShortExact := by
  let r := compactIntegralSheafStep (k := k) m d e C n
  let q := compactReductionToTwo (k := k) m d e C n
  have : Epi q := reductionToTwo_epi m d e C n
  have : ∀ x, (P x).Additive := fun x ↦ (P x).additive_of_preserves_binary_products
  obtain ⟨i,z,ri,short⟩ := FiniteCoefficientQuotients.exists_shortExact_of_reductions
    (P) geometricStalks_conservative r q 2 (2^n)
    (fun t ↦ (ModuleCat.epi_iff_surjective _).mp (inferInstanceAs (Epi ((P t).map r))))
    (fun t ↦ (ModuleCat.epi_iff_surjective _).mp (inferInstanceAs (Epi ((P t).map q))))
    (fun t ↦ by
      obtain ⟨ι,h,b⟩ := compactStalkCoordinates (k := k) m d e C t
      let coord (j v : ℕ) := Nonempty ((P t).obj (F j) ≃+ (ι → ZMod v))
      exact ⟨ι,h,b n,Eq.mp (congrArg (coord (n+1)) (pow_succ' (2:ℕ) n)) (b (n+1)),
        Eq.mp (congrArg (coord 1) (pow_one (2:ℕ))) (b 1)⟩)
  refine ⟨i,z,ri,?_,short⟩
  apply (cancel_epi r).mp
  rw [← Category.assoc,ri,Preadditive.nsmul_comp,Preadditive.comp_nsmul,
    Category.id_comp,Category.comp_id]
end Coefficients

variable {k : Type} [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)] (m d e : k)
local notation "π₀" => pencilLineProjection k
local notation "C" => parameterCompactification k (fixedSquareDiscriminant m d e)
local notation "F" n => compactIntegralSheaf (k := k) m d e C n
local notation "V" n => arithmeticCompactLevel m d e n 1
local notation "H" => arithmeticPullback π₀ AddCommGrpCat ⋙ Sheaf.functorH.{0} _ 1

/-- The integral-sheaf transition and the original semilinear transition
induce the same map on arithmetic cohomology. -/
theorem arithmeticFirst_step_apply (n : ℕ) (x : V (n+1)) :
    realizedLinearMap (H) (compactIntegralSheafStep (k := k) m d e (C) n) x =
      arithmeticCompactStep m d e n 1 x := by
  let h := reduce k n.le_succ
  let v := extendCoefficientMap (C).j h (torsionTwistedDualReduction k m d e n)
  let U := sheafCompose (C).Xbar.smallEtaleTopology (forget₂ (ModuleCat.{0} (Integral k)) AddCommGrpCat.{0})
  have w : U.map (compactIntegralSheafStep (k := k) m d e (C) n) = underlyingCoefficientMap h v := by
    apply Sheaf.hom_ext
    ext W y
    rfl
  exact ConcreteCategory.congr_hom ((H).congr_map w) x

/-- The actual composite of cohomological reductions to precision one. -/
def arithmeticFirstReductionToTwo (n : ℕ) : (V (n+1)) →ₗ[Integral k] (V 1) :=
  realizedLinearMap (H) (compactReductionToTwo (k := k) m d e (C) n)

private theorem realizedLinearMap_composite_multiple {X : Scheme.{0}} {R : Type} [CommRing R]
    (T : Sheaf X.smallEtaleTopology AddCommGrpCat.{0} ⥤ AddCommGrpCat.{0}) [T.Additive]
    {A B : Sheaf X.smallEtaleTopology (ModuleCat.{0} R)} (f : A ⟶ B) (g : B ⟶ A)
    (a : ℕ) (w : f ≫ g = a • 𝟙 A) (x : realizedModule T A) :
    realizedLinearMap T g (realizedLinearMap T f x) = a • x := by
  let U := sheafCompose X.smallEtaleTopology (forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0})
  have : U.Additive := ⟨fun {X Y} f g ↦ by apply Sheaf.hom_ext; ext W y; rfl⟩
  let P := U ⋙ T
  have : P.Additive := inferInstanceAs ((U ⋙ T).Additive)
  have h := P.congr_map w
  rw [Functor.map_comp,Functor.map_nsmul,P.map_id] at h
  exact ConcreteCategory.congr_hom h x

/-- The reverse coefficient sequence embeds first cohomology at precision n
into precision n+1. Its image is exactly the kernel of reduction to two. -/
theorem arithmeticFirst_double_exact (n : ℕ) :
    ∃ i : (V n) →ₗ[Integral k] (V (n+1)),
      Function.Injective i ∧
      (∀ x, i (arithmeticCompactStep m d e n 1 x) = (2 : ℕ) • x) ∧
      (∀ x, arithmeticCompactStep m d e n 1 (i x) = (2 : ℕ) • x) ∧
      (∀ x, arithmeticFirstReductionToTwo m d e n x = 0 ↔ ∃ y, i y = x) := by
  obtain ⟨i,z,ri,ir,short⟩ := compactCoefficient_double_shortExact (k := k) m d e (C) n
  let S := ShortComplex.mk i (compactReductionToTwo m d e (C) n) z
  have s := arithmeticPullback_shortExact π₀ _ (shortExact_underlyingAbelian S short)
  let u : (V n) →ₗ[Integral k] (V (n+1)) := realizedLinearMap (H) i
  refine ⟨u,(injective_iff_map_eq_zero u).mpr ?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy⟩ := Sheaf.H.longSequence_exact₁ s x hx (n₀ := 0) rfl
    have h := (pulledCompactAbelian_degreeZero m d e 1).elim y 0
    exact hy.symm.trans ((congrArg (Sheaf.H.δ s 0 1 rfl) h).trans (Sheaf.H.δ s 0 1 rfl).map_zero)
  · intro x
    exact (congrArg u (arithmeticFirst_step_apply m d e n x).symm).trans
      (realizedLinearMap_composite_multiple (H) _ i 2 ri x)
  · intro x
    exact (arithmeticFirst_step_apply m d e n (u x)).symm.trans
      (realizedLinearMap_composite_multiple (H) i _ 2 ir x)
  · exact (ShortComplex.ab_exact_iff_function_exact _).mp (Sheaf.H.longSequence_exact₂' s 1)

end DimensionGrowth.FixedSquareEllipticOpen
