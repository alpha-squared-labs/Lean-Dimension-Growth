/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierCharacterFlat
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CompactSupportConnectingMap

/-! The connecting map for the Stacks compact Frobenius, specialized on the
dyadic group-ring tower. This gives the inverse excision bound for an open. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
open Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
open ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize

variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
local notation "Λ" => Integral k
/-- Apply the given character after taking the inverse limit in the module
universe used by Stacks. -/
abbrev stacksCharacterLimit : (ℕᵒᵖ ⥤ ModuleCat.{1} (Λ)) ⥤ ModuleCat.{1} Coeff :=
  lim ⋙ ModuleCat.extendScalars.{0,0,1} (specialize k ι ψ)

theorem stacksCharacterLimit_exact {A B C : ℕᵒᵖ ⥤ ModuleCat.{1} (Λ)}
    (a : A ⟶ B) (b : B ⟶ C) (exactAt : ∀ n, Function.Exact (a.app n) (b.app n)) (fin : ∀ n, Finite (A.obj n)) :
    Function.Exact ((stacksCharacterLimit ι ψ).map a) ((stacksCharacterLimit ι ψ).map b) := by
  let := (specialize k ι ψ).toAlgebra
  have : Module.Flat (Λ) Coeff := RingHom.flat_algebraMap_iff.mp (specialize_flat k ι ψ)
  exact Module.Flat.lTensor_exact Coeff (ModuleCat.exact_limMap_of_finite a b exactAt fin)

variable {K Ω : Type} [Field K] [Fintype K] [Field Ω] [Algebra K Ω] {X Z U : Scheme.{0}}
  (f : X ⟶ Spec (.of K)) (J : CompactificationOf (Over.mk f)) (p q : ℕ) [Fact p.Prime] [CharP K p] (card : Fintype.card K=p^q)
  (z : Z ⟶ X) [IsClosedImmersion z] (u : U ⟶ X) [IsOpenImmersion u] (complement : Set.range u.base = (Set.range z.base)ᶜ)
  (D : ℕᵒᵖ ⥤ EtaleModules.{0,0} (Integral k) X)
local notation "O" => etaleModuleOpenPart (Λ) u
local notation "C" => etaleModuleClosedPart (Λ) z
local notation "H" i:arg => compactSupportSheafCohomology (Λ) f J Ω i
local notation "φ" i:arg => compactSupportSheafFrobenius (Λ) f J Ω p q card i
local notation "ε" => (etaleModuleExtensionByZeroAdj.{0,0} (Λ) u).counit
local notation "η" => (etaleModuleInverseImageAdj.{0,0} (Λ) z).unit
local notation "hex" F:arg => (shortExact_etaleModuleExtensionByZero_directImage (Λ) z u complement F).choose_spec
local notation "sp" => stacksCharacterLimit ι ψ

include complement in
def stacksOpenBoundary (i d : ℤ) (step : i+1=d) : (D ⋙ (C)) ⋙ (H i) ⟶ (D ⋙ (O)) ⋙ (H d) where
  app n := compactSupportSheafδ (Λ) f J Ω p q card (hex (D.obj n)) i d step
  naturality {n m} v := compactSupportSheafδ_naturality (Λ) f J Ω p q card (hex (D.obj n)) (hex (D.obj m))
    (ShortComplex.homMk ((O).map (D.map v)) (D.map v) ((C).map (D.map v)) ((ε).naturality _) ((η).naturality _)) i d step

local notation "δ" i:arg d:arg h:arg => stacksOpenBoundary (Ω:=Ω) f J p q card z u complement D i d h
local notation "incl" d:arg => Functor.whiskerLeft D (Functor.whiskerRight (ε) (H d))
local notation "π₁" i:arg => Functor.whiskerLeft (D ⋙ (O)) (φ i)
local notation "π₂" i:arg => Functor.whiskerLeft D (φ i)
local notation "π₃" i:arg => Functor.whiskerLeft (D ⋙ (C)) (φ i)

omit [Fintype k] in
theorem stacksOpenBoundary_commute (i d : ℤ) (step : i+1=d) : (π₃ i) ≫ (δ i d step) = (δ i d step) ≫ (π₁ d) :=
  NatTrans.ext (funext fun n ↦ compactSupportSheafδ_frobenius (Λ) f J Ω p q card (hex (D.obj n)) i d step)

theorem stacksOpenBoundary_exact (i d : ℤ) (step : i+1=d) (finite : ∀ n, Finite ((H i).obj ((C).obj (D.obj n)))) :
    Function.Exact ((sp).map (δ i d step)) ((sp).map (incl d)) := by
  apply stacksCharacterLimit_exact ι ψ _ _ _ finite
  intro n
  let S := hex (D.obj n)
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((DerivedCategory.homologyFunctor (ModuleCat.{1} (Λ)) 0).homologySequence_exact₁ _
      (compactSupportFrobeniusTriangle_distinguished.{0,0} (Λ) f J Ω p q card (sheafSingleShortComplex_shortExact (Λ) S)
        (plus_single (Λ) ((O).obj (D.obj n))) (plus_single (Λ) (D.obj n)) (plus_single (Λ) ((C).obj (D.obj n)))) i d step)

include p q card complement in
/-- Finiteness of the canonical compact character module on the open follows
from finiteness of the two affine modules in the adjacent exact sequence. -/
theorem stacksSignedOpen_finite (i d : ℤ) (step : i+1=d) (finite : ∀ n, Finite ((H i).obj ((C).obj (D.obj n))))
    [Module.Finite Coeff ((sp).obj ((D ⋙ (C)) ⋙ (H i)))]
    [Module.Finite Coeff ((sp).obj (D ⋙ (H d)))] : Module.Finite Coeff ((sp).obj ((D ⋙ (O)) ⋙ (H d))) := by
  have : Module.Finite Coeff ((sp).obj (D ⋙ 𝟭 _ ⋙ (H d))) := inferInstanceAs (Module.Finite Coeff ((sp).obj (D ⋙ (H d))))
  let a := ((sp).map (δ i d step)).hom
  let b := ((sp).map (incl d)).hom
  have h : b.ker = a.range := (stacksOpenBoundary_exact ι ψ (Ω:=Ω) f J p q card z u complement D i d step finite).linearMap_ker_eq
  let kerFinite : Module.Finite Coeff b.ker := h ▸ inferInstanceAs (Module.Finite Coeff a.range)
  let quotFinite : Module.Finite Coeff ((sp).obj ((D ⋙ (O)) ⋙ (H d)) ⧸ b.ker) := Module.Finite.equiv b.quotKerEquivRange.symm
  exact @Module.Finite.of_submodule_quotient Coeff _ _ _ _ b.ker kerFinite quotFinite

include complement in
/-- For the actual canonical compact Frobenius, every root on the open is a
root on the ambient scheme or on its closed complement one degree earlier. -/
theorem stacksSignedOpen_root (i d : ℤ) (step : i+1=d) (finite : ∀ n, Finite ((H i).obj ((C).obj (D.obj n))))
    [Module.Finite Coeff ((sp).obj ((D ⋙ (C)) ⋙ (H i)))] [Module.Finite Coeff ((sp).obj ((D ⋙ (O)) ⋙ (H d)))]
    [Module.Finite Coeff ((sp).obj (D ⋙ (H d)))] {α : ℂ} (root : (((sp).map (π₁ d)).hom.charpoly.map ι).IsRoot α) :
    (((sp).map (π₃ i)).hom.charpoly.map ι).IsRoot α ∨ (((sp).map (π₂ d)).hom.charpoly.map ι).IsRoot α := by
  have boundary := stacksOpenBoundary_commute (Ω:=Ω) f J p q card z u complement D i d step
  have inclusion : (π₁ d) ≫ (incl d) = (incl d) ≫ (π₂ d) := NatTrans.ext (funext fun n ↦ ((φ d).naturality ((ε).app (D.obj n))).symm)
  have : Module.Finite Coeff ((sp).obj (D ⋙ 𝟭 _ ⋙ (H d))) := inferInstanceAs (Module.Finite Coeff ((sp).obj (D ⋙ (H d))))
  refine isRoot_charpoly_map_or_of_exact ι (j:=((sp).map (δ i d step)).hom) (p:=((sp).map (incl d)).hom) ?_ ?_
    (stacksOpenBoundary_exact ι ψ (Ω:=Ω) f J p q card z u complement D i d step finite) root
  · intro x
    simpa only [Functor.map_comp,ModuleCat.hom_comp,LinearMap.comp_apply] using congrArg (fun a ↦ ((sp).map a).hom x) boundary
  · intro x
    simpa only [Functor.map_comp,ModuleCat.hom_comp,LinearMap.comp_apply] using congrArg (fun a ↦ ((sp).map a).hom x) inclusion

end DimensionGrowth.Deligne
