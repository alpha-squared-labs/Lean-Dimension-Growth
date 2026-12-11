/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CompactSupports.DeligneStacksOpenTrace
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CompactSupportTorsionVanishing

/-! The two endpoint connecting spectra vanish in the geometric dimension
range for every tower of torsion sheaves. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
open ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize

private theorem emptyImageSpectrum {A B : FrobeniusModule} (a : A.Map B) (h : Subsingleton A.space ∨ Subsingleton B.space) :
    a.imageSpectrum = 0 := by
  have trivial : Subsingleton a.hom.range := by
    rcases h with h|h
    · have z : a.hom = 0 := LinearMap.ext fun x ↦ by rw [Subsingleton.elim x 0,map_zero]; rfl
      rw [z,LinearMap.range_zero]
      infer_instance
    · infer_instance
  unfold FrobeniusModule.Map.imageSpectrum
  rw [Subsingleton.elim (B.frobenius.restrict a.range_stable) 1,LinearMap.charpoly_one,Module.finrank_zero_of_subsingleton,pow_zero,Polynomial.roots_one]
  rfl

private theorem smallCoordinates_subsingleton {V : ModuleCat.{1} ℂ} [Module.Finite ℂ V] (φ : V ⟶ V) (h : IsZero V) :
    Subsingleton (FrobeniusModule.ofFiniteCoordinates φ).space := by
  have := ModuleCat.subsingleton_of_isZero h
  exact (Module.finBasis ℂ V).equivFun.surjective.subsingleton

variable {k K Ω : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
  [Field K] [Fintype K] [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] {X Z U : Scheme.{0}}
  (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f] [QuasiCompact f] (J : CompactificationOf (Over.mk f))
  (p q : ℕ) [Fact p.Prime] [CharP K p] (card : Fintype.card K=p^q)
  (z : Z ⟶ X) [IsClosedImmersion z] (u : U ⟶ X) [IsOpenImmersion u] (complement : Set.range u.base = (Set.range z.base)ᶜ)
  (D : ℕᵒᵖ ⥤ EtaleModules.{0,0} (Integral k) X)
local notation "Λ" => Integral k
local notation "O" => etaleModuleOpenPart (Λ) u
local notation "C" => etaleModuleClosedPart (Λ) z
local notation "H" i:arg => compactSupportSheafCohomology (Λ) f J Ω i
local notation "φ" i:arg => compactSupportSheafFrobenius (Λ) f J Ω p q card i
local notation "sp" => stacksComplexCharacterLimit ι ψ
local notation "π₁" i:arg => Functor.whiskerLeft (D ⋙ (O)) (φ i)
local notation "π₂" i:arg => Functor.whiskerLeft D (φ i)
local notation "π₃" i:arg => Functor.whiskerLeft (D ⋙ (C)) (φ i)

private theorem stacksComplexCharacterLimit_isZero (T : ℕᵒᵖ ⥤ ModuleCat.{1} (Λ)) (h : ∀ n, IsZero (T.obj n)) :
    IsZero ((sp).obj T) :=
  (ModuleCat.extendScalars.{0,0,1} (specialize k ι ψ) ⋙ ModuleCat.extendScalars.{0,0,1} ι).map_isZero
    ((IsZero.iff_id_eq_zero _).2 (limit.hom_ext fun n ↦ (h n).eq_of_tgt _ _))

omit [Fintype k] [Fintype K] [IsAlgClosed Ω] [LocallyOfFiniteType f] [QuasiCompact f] in
theorem stacksCompactSheaf_negative (F : EtaleModules.{0,0} (Λ) X) (i : ℤ) (neg : i < 0) : IsZero ((H i).obj F) := by
  let V := (sheafSingleComplex (Λ)).obj F
  have : V.obj.IsStrictlyGE 0 := inferInstanceAs (CochainComplex.IsStrictlyGE ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj F) 0)
  have := isGE_compactSupportFrobeniusFunctor_obj.{0,0} (Λ) f J Ω V 0
  exact DerivedCategory.Plus.isZero_homology_of_isGE _ 0 i neg

variable (finU : ∀ (i : ℤ) (n : ℕᵒᵖ), Finite ((((D ⋙ etaleModuleOpenPart (Integral k) u) ⋙ compactSupportSheafCohomology (Integral k) f J Ω i).obj n) : ModuleCat.{1} (Integral k)))
  (finX : ∀ (i : ℤ) (n : ℕᵒᵖ), Finite (((D ⋙ compactSupportSheafCohomology (Integral k) f J Ω i).obj n) : ModuleCat.{1} (Integral k)))
  (finZ : ∀ (i : ℤ) (n : ℕᵒᵖ), Finite ((((D ⋙ etaleModuleClosedPart (Integral k) z) ⋙ compactSupportSheafCohomology (Integral k) f J Ω i).obj n) : ModuleCat.{1} (Integral k)))
  [∀ i : ℤ, Module.Finite ℂ ((stacksComplexCharacterLimit ι ψ).obj ((D ⋙ etaleModuleOpenPart (Integral k) u) ⋙ compactSupportSheafCohomology (Integral k) f J Ω i))]
  [∀ i : ℤ, Module.Finite ℂ ((stacksComplexCharacterLimit ι ψ).obj (D ⋙ compactSupportSheafCohomology (Integral k) f J Ω i))]
  [∀ i : ℤ, Module.Finite ℂ ((stacksComplexCharacterLimit ι ψ).obj ((D ⋙ etaleModuleClosedPart (Integral k) z) ⋙ compactSupportSheafCohomology (Integral k) f J Ω i))]

include complement finU finX finZ in
theorem stacksBoundedSignedOpen_powerTrace (d : ℕ) (dim : topologicalKrullDim X ≤ d)
    (torsion : ∀ n, ∃ m : ℕ, 0 < m ∧ m • 𝟙 (D.obj n) = 0) (e : ℕ) :
    (∑ i ∈ Finset.range (2*d+1), (-1 : ℂ)^i * ((((sp).map (π₁ (i:ℤ))).hom.charpoly.roots.map (·^e)).sum)) =
      (∑ i ∈ Finset.range (2*d+1), (-1 : ℂ)^i * ((((sp).map (π₂ (i:ℤ))).hom.charpoly.roots.map (·^e)).sum)) -
      ∑ i ∈ Finset.range (2*d+1), (-1 : ℂ)^i * ((((sp).map (π₃ (i:ℤ))).hom.charpoly.roots.map (·^e)).sum) := by
  apply stacksSignedOpen_powerTrace ι ψ (Ω:=Ω) f J p q card z u complement D finU finX finZ (2*d+1) e
  · apply emptyImageSpectrum _ (Or.inl _)
    exact smallCoordinates_subsingleton _ (stacksComplexCharacterLimit_isZero ι ψ _ fun n ↦
      stacksCompactSheaf_negative (Ω:=Ω) f J ((C).obj (D.obj n)) (-1) (by decide))
  · apply emptyImageSpectrum _ (Or.inr _)
    apply smallCoordinates_subsingleton
    apply stacksComplexCharacterLimit_isZero
    intro n
    obtain ⟨m,pos,kill⟩ := torsion n
    have h : m • 𝟙 ((O).obj (D.obj n)) = 0 := by rw [← (O).map_id,← Functor.map_nsmul,kill,Functor.map_zero]
    exact isZero_compactSupportFrobeniusCohomologyGroup_single_of_nsmul_eq_zero f J Ω (Λ) ((O).obj (D.obj n)) m pos h d dim ((2*d+1:ℕ):ℤ) (by omega)

end DimensionGrowth.Deligne
