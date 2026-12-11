/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CompactSupports.DeligneStacksCharacterExcision
import Mathlib.GroupTheory.Index

/-! At each finite coefficient precision the open compact group is finite
when the preceding closed and ambient groups are finite. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
open ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
variable {k : Type} [Field k]
local notation "Λ" => Integral k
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


local notation "δ" i:arg d:arg h:arg => stacksOpenBoundary (Ω:=Ω) f J p q card z u complement D i d h
local notation "incl" d:arg => Functor.whiskerLeft D (Functor.whiskerRight (ε) (H d))
local notation "π₁" i:arg => Functor.whiskerLeft (D ⋙ (O)) (φ i)
local notation "π₂" i:arg => Functor.whiskerLeft D (φ i)
local notation "π₃" i:arg => Functor.whiskerLeft (D ⋙ (C)) (φ i)

include p q card complement in
theorem stacksOpenLevel_finite (i d : ℤ) (step : i+1=d) (n : ℕᵒᵖ)
    [Finite ((H i).obj ((C).obj (D.obj n)))] [Finite ((H d).obj (D.obj n))] :
    Finite ((H d).obj ((O).obj (D.obj n))) := by
  let S := hex (D.obj n)
  let a := ((δ i d step).app n).hom.toAddMonoidHom
  let b := ((incl d).app n).hom.toAddMonoidHom
  have exactAt : Function.Exact a b := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((DerivedCategory.homologyFunctor (ModuleCat.{1} (Λ)) 0).homologySequence_exact₁ _
      (compactSupportFrobeniusTriangle_distinguished.{0,0} (Λ) f J Ω p q card (sheafSingleShortComplex_shortExact (Λ) S)
        (plus_single (Λ) ((O).obj (D.obj n))) (plus_single (Λ) (D.obj n)) (plus_single (Λ) ((C).obj (D.obj n)))) i d step)
  have ka : b.ker = a.range := AddSubgroup.ext fun x ↦ exactAt x
  have : Finite (((D ⋙ (C)) ⋙ (H i)).obj n) := inferInstanceAs (Finite ((H i).obj ((C).obj (D.obj n))))
  have fa : Finite a.range := Finite.of_surjective _ a.rangeRestrict_surjective
  have fb : Finite b.range := Finite.of_injective (fun (x : b.range) ↦ (show (H d).obj (D.obj n) from x.1)) Subtype.val_injective
  exact b.finite_iff_finite_ker_range.mpr ⟨ka.symm ▸ fa,fb⟩

end DimensionGrowth.Deligne
