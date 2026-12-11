/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.Stratification.TopWeightExactMonodromyTowers
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.DirectImageConnectingMap
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.HomologySequence

/-! The three exact positions of open–closed localization for the fraction
field monodromy of the actual relative compact rows over the parameter base.
The same connecting map commutes with the entire arithmetic group. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  IrreducibleSpace.connectedSpace

variable {R L : Type} [CommRing R] [Field L] (c : R →+* L)
    {X Y U Z : Scheme.{0}} (f : X ⟶ Y) (J : CompactificationOf (Over.mk f))
    (u : U ⟶ X) [IsOpenImmersion u] (z : Z ⟶ X) [IsClosedImmersion z]
    (cover : Set.range u.base = (Set.range z.base)ᶜ)
    (D : ℕᵒᵖ ⥤ EtaleModules.{0,0} R X)
local notation "O" => etaleModuleOpenPart R u
local notation "C" => etaleModuleClosedPart R z
local notation "ε" => (etaleModuleExtensionByZeroAdj.{0,0} R u).counit
local notation "η" => (etaleModuleInverseImageAdj.{0,0} R z).unit
local notation "Φ" => derivedLowerShriek.{0,0} f J R
local notation "H" i:arg => lowerShriekHomology R f J (i)
local notation "hex" d:arg => moduleOpenClosedShortComplex_shortExact R u z cover (D.obj (d))

/-- Connecting map of the relative compact sheaf diagrams, before taking
the stalk, inverse limit or fraction field. -/
@[expose] def relativeCompactExcisionBoundary (i j : ℤ) (h : i+1=j) :
    (D ⋙ (C)) ⋙ H i ⟶ (D ⋙ (O)) ⋙ H j where
  app d := singleHomologyδ (Φ) (hex d) i j h
  naturality {d e} g := singleHomologyδ_naturality (Φ) (moduleOpenClosedShortComplexMap R u z cover (D.map g))
    (hex d) (hex e) i j h

/-- The open inclusion on the compact rows of the given coefficient diagram. -/
@[expose] def relativeCompactOpenArrow (i : ℤ) : ((D ⋙ (O)) ⋙ H i) ⟶ (D ⋙ H i) where
  app d := (H i).map ((ε).app (D.obj d))
  naturality {m n} t := by
    change (H i).map ((O).map (D.map t)) ≫ _ = _ ≫ (H i).map (D.map t)
    rw [←Functor.map_comp, ←Functor.map_comp]
    exact (H i).congr_map ((ε).naturality (D.map t))

/-- Restriction to the closed piece on the actual compact rows. -/
@[expose] def relativeCompactClosedArrow (i : ℤ) : (D ⋙ H i) ⟶ ((D ⋙ (C)) ⋙ H i) where
  app d := (H i).map ((η).app (D.obj d))
  naturality {m n} t := by
    change (H i).map (D.map t) ≫ _ = _ ≫ (H i).map ((C).map (D.map t))
    rw [←Functor.map_comp, ←Functor.map_comp]
    exact (H i).congr_map ((η).naturality (D.map t))

local notation "inc" i:arg => relativeCompactOpenArrow f J u D (i)
local notation "proj" i:arg => relativeCompactClosedArrow f J z D (i)
local notation "δ" i:arg j:arg h:arg => relativeCompactExcisionBoundary f J u z cover D (i) (j) (h)

variable (x : GeometricPoint Y)
local notation "rat" α:arg => (arithmeticMonodromyFractionMap c x (α)).hom.hom
local notation "lisse" F:arg => ∀ d, Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant R Y.smallEtaleTopology ((F).obj d)
local notation "fib" => (Scheme.pointSmallEtale x.hom).sheafFiber (A:=ModuleCat.{1} R)
local notation "finiteₓ" F:arg => ∀ d, Finite ((fib).obj ((F).obj d))

/-- Exactness of any three-term sequence is preserved by a marked geometric module stalk. -/
theorem exactAtMarkedGeometricStalk (S : ShortComplex (EtaleModules.{0,0} R Y)) (h : S.Exact) :
    Function.Exact ((fib).map S.f).hom ((fib).map S.g).hom := by
  have : AB5OfSize.{0,0} (ModuleCat.{1} R) := AlgebraicGeometry.aB5OfSize_moduleCat_of_univLE.{0,1,0} R
  have : PreservesFiniteLimits (fib) := inferInstance
  have : (fib).Additive := Functor.additive_of_preserves_binary_products _
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (h.map (fib))

/-- The actual three positions at the marked geometric stalk, at every
precision. The boundary is induced by the same sheaf-level triangle. -/
theorem relativeCompactExcision_stalkExact (i j : ℤ) (next : i+1=j) (d : ℕᵒᵖ) :
    let p := (fib).map ((inc i).app d)
    let q := (fib).map ((proj i).app d)
    let r := (fib).map ((δ i j next).app d)
    let s := (fib).map ((inc j).app d)
    Function.Exact p.hom q.hom ∧ Function.Exact q.hom r.hom ∧ Function.Exact r.hom s.hom := by
  refine ⟨?_, ?_, ?_⟩
  · exact exactAtMarkedGeometricStalk x _ (singleHomology_exact₂ (Φ) (hex d) i)
  · exact exactAtMarkedGeometricStalk x _ (singleHomology_exact₃ (Φ) (hex d) i j next)
  · exact exactAtMarkedGeometricStalk x _ (singleHomology_exact₁ (Φ) (hex d) i j next)

end DimensionGrowth.Deligne
