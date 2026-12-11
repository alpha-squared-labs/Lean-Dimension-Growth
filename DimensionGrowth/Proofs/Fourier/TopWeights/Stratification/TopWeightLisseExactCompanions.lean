/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.Stratification.TopWeightSmoothCurveFamilyLocus
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LisseKernelTrace
import TauCeti.LinearAlgebra.Charpoly.Quotient

/-! Real companions through short exact sequences of arithmetic lisse sheaves
on a parameter stratum. The complement in a quotient is the global arithmetic
kernel, with no purity assumption on the stalks or constituents. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale Stacks.EtaleCohomology Matrix
open Stacks.Frobenius
namespace DimensionGrowth
set_option quotPrecheck false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring

variable (B : BigEtaleSite.{0}) (X : B.Scheme) [IsNoetherian X.obj]
    {ℓ : ℕ} [Fact ℓ.Prime] {k : Type} [Field k] [Finite k]
    (f : X.obj ⟶ Spec (.of k)) [LocallyOfFiniteType f] (ι : ℚ_[ℓ] →+* ℂ)

local notation "Realizable" F:arg => LAdicSheaf.IsIotaRealizable B X ℓ f (F) ι
local notation "Frob" F:arg y:arg => LAdicSheaf.rationalStalkFrobenius B X ℓ (F) (y).val (finite_residueField f (y).val (y).property)
local notation "stalk" γ:arg y:arg => LAdicSheaf.rationalStalkMap (γ) (geometricPointAt X.obj (y).val)

private theorem real_coeff_product {P Q : Polynomial ℚ_[ℓ]}
    (p : ∀ j, ι (P.coeff j) ∈ Set.range ((↑) : ℝ → ℂ))
    (q : ∀ j, ι (Q.coeff j) ∈ Set.range ((↑) : ℝ → ℂ)) (j : ℕ) :
    ι ((P * Q).coeff j) ∈ Set.range ((↑) : ℝ → ℂ) := by
  rw [Polynomial.coeff_mul,map_sum]
  apply Complex.ofRealHom.range.sum_mem
  intro ij _
  rw [map_mul]
  exact Complex.ofRealHom.range.mul_mem (p _) (q _)

private theorem charpoly_frobenius_biprod (A C : LAdicSheaf.{0,1} B X ℓ) (y : closedPoints X.obj) :
    (Frob (A ⊞ C) y).charpoly = (Frob A y).charpoly * (Frob C y).charpoly := by
  have := finite_residueField f y.val y.property
  exact LAdicSheaf.charpoly_rationalStalkEnd_biprod A C (frobeniusPointHom X.obj y.val)

/-- For a short exact sequence on rational stalks on the stratum, realizability
of the middle sheaf is equivalent to realizability of both outside sheaves.
No splitting of the arithmetic representations or weight filtration is used. -/
theorem lisseRealizable_shortExact_iff {A M C : LAdicSheaf.{0,1} B X ℓ}
    (lA : A.IsLisse) (lC : C.IsLisse) (a : A ⟶ M) (c : M ⟶ C)
    (seq : ∀ y : closedPoints X.obj, Function.Injective (stalk a y) ∧
      Function.Exact (stalk a y) (stalk c y) ∧ Function.Surjective (stalk c y)) :
    Realizable M ↔ Realizable A ∧ Realizable C := by
  have mult (y : closedPoints X.obj) : (Frob M y).charpoly = (Frob A y).charpoly * (Frob C y).charpoly := by
    have := finite_residueField f y.val y.property
    obtain ⟨hinj,ex,hsurj⟩ := seq y
    exact LinearMap.charpoly_eq_mul_of_exact hinj hsurj ex
      (LAdicSheaf.rationalStalkEnd_comp_rationalStalkMap a (frobeniusPointHom X.obj y.val))
      (LAdicSheaf.rationalStalkEnd_comp_rationalStalkMap c (frobeniusPointHom X.obj y.val)).symm
  simp only [LAdicSheaf.isIotaRealizable_iff_charpoly]
  constructor
  · rintro ⟨D,hD,real⟩
    constructor
    · refine ⟨C ⊞ D,lC.biprod hD,fun y j ↦ ?_⟩
      rw [charpoly_frobenius_biprod B X f C D y,←mul_assoc,←mult]
      exact real y j
    · refine ⟨A ⊞ D,lA.biprod hD,fun y j ↦ ?_⟩
      rw [charpoly_frobenius_biprod B X f A D y,←mul_assoc,mul_comm (Frob C y).charpoly,←mult]
      exact real y j
  · rintro ⟨⟨A',la,ra⟩,⟨C',lc,rc⟩⟩
    refine ⟨A' ⊞ C',la.biprod lc,fun y j ↦ ?_⟩
    rw [mult,charpoly_frobenius_biprod B X f A' C' y,mul_mul_mul_comm]
    exact real_coeff_product ι (ra y) (rc y) j

variable [ConnectedSpace X.obj]

/-- A rationally surjective map from a realizable lisse sheaf supplies an
arithmetic companion for its lisse quotient. Only the map and surjectivity
on closed-point rational stalks are required. -/
theorem lisseRealizable_of_surjective {A C : LAdicSheaf.{0,1} B X ℓ}
    (lA : A.IsLisse) (lC : C.IsLisse) (a : A ⟶ C)
    (onto : ∀ y : closedPoints X.obj, Function.Surjective (stalk a y))
    (source : Realizable A) : Realizable C := by
  obtain ⟨K,lK,split⟩ := LAdicSheaf.exists_isLisse_trace_rationalStalkFrobenius_pow_eq_add B X ℓ f lA lC a onto
  obtain ⟨D,lD,real⟩ := source
  refine ⟨K ⊞ D,lK.biprod lD,fun y m hm ↦ ?_⟩
  rw [LAdicSheaf.trace_rationalStalkFrobenius_biprod_pow,←add_assoc,←split]
  exact real y m hm

/-- A realizable arithmetic sheaf with the Frobenius polynomials of ρ
provides a single continuous companion for ρ at all closed points. -/
theorem representation_realizable_of_lisseSource
    (x : GeometricPoint X.obj) {r : ℕ} (ρ : EtaleFundamentalGroup X.obj x →* GL (Fin r) ℚ_[ℓ])
    (F : LAdicSheaf.{0,1} B X ℓ) (source : Realizable F)
    (comparePol : ∀ y : closedPoints X.obj, (Frob F y).charpoly = (ρ (geometricFrobeniusFamily f x y)).val.charpoly) :
    IsIotaRealizable f x ι ρ := by
  obtain ⟨D,lD,real⟩ := (LAdicSheaf.isIotaRealizable_iff_charpoly B X ℓ f F ι).mp source
  obtain ⟨s,τ,ct,α,β,n,ab,ba⟩ := LAdicSheaf.exists_representationSheaf_isogeny_of_isLisse ℓ
    (B:=B) (X:=X) (x:=x) (F:=D) lD
  refine ⟨s,τ,ct,fun y j ↦ ?_⟩
  have := finite_residueField f y.val y.property
  have cmp : (Frob D y).charpoly = (τ (geometricFrobeniusFamily f x y)).val.charpoly :=
    (LAdicSheaf.charpoly_rationalStalkEnd_of_isogeny B X ℓ α β n ab ba (frobeniusPointHom X.obj y.val)).trans
      (charpoly_rationalStalkFrobenius_representationSheaf_eq B X x f τ ct y)
  rw [←comparePol,←cmp]
  exact real y j

end DimensionGrowth
