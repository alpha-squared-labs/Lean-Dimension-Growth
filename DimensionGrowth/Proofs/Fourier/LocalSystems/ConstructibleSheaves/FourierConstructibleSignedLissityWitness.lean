/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierOriginalPhaseCompactModule
public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierGenericFibreSupportCut
public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierIntegralCompactFibreDiagram

/-! A lissity certificate on an immersed parameter stratum for genuinely
constructible fibres. It uses the original coordinates or their signed joint
graph, the actual cut and the entire compact cohomology tower. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open Stacks.EtaleCohomology Stacks.ConstantSheaf
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients EtaleCompactSections
open EtaleLinearHom BettiPhaseGraph Deligne KummerSign
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 550000
variable {k : Type} [Field k] [Fintype k] {p n : ℕ}
local notation "Ω" => Alg k

/-- Only the original support, with its original two functions, and the
joint graph carrying these same functions as coordinates can be labelled. -/
inductive OriginalSignedSupport (A : Phase k p n) (z : Vec (Alg k) p) :
    {m : ℕ} → Set (Vec (Alg k) m) → (Vec (Alg k) m → Alg k) → (Vec (Alg k) m → Alg k) → Prop where
  | source : OriginalSignedSupport A z (A.domain z) (A.value z) (A.unit z)
  | graph : OriginalSignedSupport A z (BettiPhaseGraph.graph (A.domain z) (A.value z) (A.unit z))
      (fun y ↦ back (m := n) y 0) (fun y ↦ back (m := n) y 1)

variable {R : Type} [CommRing R] [Nontrivial R] [Algebra k R] (r u : R)
    (T : OpenClosedCut (Spec (.of R)))
local notation "sp" φ:arg => Spec.map (CommRingCat.ofHom φ)

/-- The source of the compact integral over a labelled parameter point must
carry the fibre's prescribed selector itself. Its selected geometric points
are exactly the original source or graph and carry the specified functions. -/
def OriginalSignedFibreLabel (A : Phase k p n) (z : Vec (Alg k) p) {Y : Scheme.{0}}
    (f : Spec (.of R) ⟶ Y) (t : Spec (.of (Alg k)) ⟶ Y) : Prop :=
  let V := pullback f t
  let v := pullback.fst f t
  let s := pullback.snd f t
  ∃ (m : ℕ) (S : Set (Vec Ω m)) (P Q : Vec Ω m → Ω), OriginalSignedSupport A z S P Q ∧
    ∃ (g : V ⟶ Spec (.of (Poly Ω m))), T.pull v = (canonicalSupportCut Ω S (m+1)).pull g ∧
      ∃ point : S → (Spec (.of Ω) ⟶ V),
        (∀ x, point x ≫ s = 𝟙 _ ∧ point x ≫ g = sp (eval x.val) ∧
          ∃ b : R →ₐ[k] Ω, point x ≫ v = sp b.toRingHom ∧ b r = P x.val ∧ b u = Q x.val) ∧
        (∀ w : Spec (.of Ω) ⟶ V, w ≫ s = 𝟙 _ → (w default ∈ (T.pull v).support ↔ ∃ x, w = point x))

variable (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (et : Algebra.Etale R (Cover u))
local notation "O" => ↥(characterOrder ι ψ)
local notation "X" => Spec (.of R)

/-- Positive precisions over the common character order, after imposing
one relative tree on their actual signed coefficient and transition maps. -/
abbrev selectedOrderDiagram : ℕᵒᵖ ⥤ EtaleModules.{0,0} (O) (X) :=
  Deligne.positivePrecision ⋙ orderTraceDiagram ι ψ k r ⋙
    tensorCoefficientRight ((extendCoeff (X) (characterOrderMap ι ψ).toRingHom).obj (signSheaf u et (Integral k))) ⋙
    T.selector (O) ⋙ sheafCompose (X).smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} (O))

local notation "D₀" => selectedOrderDiagram r u T ι ψ et
variable (B : BigEtaleSite.{0}) (Z : B.Scheme) (f : Spec (.of R) ⟶ Z.obj)
    (j : CompactificationOf (Over.mk f)) (i : ℕ)
local notation "M" => ModuleCat.{1} (O)
local notation "J" => SmallEtale.topology B Z.obj Z.property
local notation "invId" => etaleModuleInverseImage.{0,0} (O) (𝟙 Z.obj)

/-- The projective system of cohomology sheaves, in a fixed module category. -/
abbrev selectedOrderCohomology :=
  ((D₀) ⋙ lowerShriekHomology (O) f j i) ⋙ (invId) ⋙ (SmallEtale.sheafEquiv B Z.obj Z.property (M)).inverse

local notation "D₁" => selectedOrderCohomology r u T ι ψ et B Z f j i
local notation "ab" => sheafCompose (J) (forget₂ (M) AddCommGrpCat.{1})
local notation "fin" => isFiniteLocallyConstantAbelianSheaf.{0,1,1} (J)
local notation "pt" x:arg => (GeometricPoint.map x (𝟙 Z.obj)).hom
local notation "fst₀" x:arg => pullback.fst f (pt x)
local notation "snd₀" x:arg => pullback.snd f (pt x)
local notation "sq₀" x:arg => IsPullback.of_hasPullback f (pt x)
local notation "st" x:arg => etaleModuleStalkFunctor.{0,1,0} B Z (O) x
local notation "rat" => ModuleCat.extendScalars.{0,0,1} (characterOrder ι ψ).val.toRingHom

/-- The actual cartesian fibre, its induced compactification and all its
degree-i integral cohomology arrows enter the characteristic-zero module. -/
abbrev selectedOrderFibreModule (x : GeometricPoint Z.obj) : ModuleCat.{1} Coeff :=
  (rat).obj (limit (((D₀) ⋙ etaleModuleInverseImage.{0,0} (O) (fst₀ x)) ⋙
    (DerivedCategory.Plus.singleFunctor _ 0) ⋙ compactlySupportedCohomologyGroup.{0,0}
      x.residueField (snd₀ x) (j.baseChange (sq₀ x)) (O) i))

theorem selectedOrderFibreModule_rank_eq [ConnectedSpace Z.obj]
    (tors : ∀ d, isTorsionPlus.{0,0} (O) (X) ((DerivedCategory.Plus.singleFunctor _ 0).obj ((D₀).obj d)))
    (lisse : ∀ d, (fin) ((ab).obj ((D₁).obj d))) (x y : GeometricPoint Z.obj) :
    Module.finrank Coeff (selectedOrderFibreModule r u T ι ψ et B Z f j i x) =
      Module.finrank Coeff (selectedOrderFibreModule r u T ι ψ et B Z f j i y) := by
  let bc (w : GeometricPoint Z.obj) := HasLimit.isoOfNatIso
    (integralCompactDiagram_stratumFibre (O) j (D₀) tors B Z (𝟙 Z.obj) w i)
  exact ((rat).mapIso ((bc x).symm ≪≫ finiteModuleStalkLimitIso B Z (O) (D₁) lisse x y ≪≫ bc y)).toLinearEquiv.finrank_eq

/-- A signature-independent witness for open/closed signed compact cohomology.
The last comparison is to the original geometric compact module itself. -/
inductive ConstructibleSignedCompactLissity {p n : ℕ} (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (A : Phase k p n) (i : ℕ) (U : Set (Vec (Alg k) p)) : Prop where
  | ofSelectedTower {b : ℕ} (size : A.bounded b) (odd : ringChar k ≠ 2)
      (B : BigEtaleSite.{0}) (Z : B.Scheme) [ConnectedSpace Z.obj]
      (a : Z.obj ⟶ Spec (.of (Poly (Alg k) p))) (immersion : IsImmersion a)
      (point : U → (Spec (.of (Alg k)) ⟶ Z.obj))
      (coords : ∀ z, point z ≫ a = sp (eval z.val))
      (image : ∀ z : Vec (Alg k) p, ∀ v : Spec (.of (Alg k)) ⟶ Z.obj, v ≫ a = sp (eval z) → z ∈ U)
      (R : Type) [CommRing R] [Nontrivial R] [Algebra k R] (r u : R) (unit : IsUnit u)
      (et : Algebra.Etale R (Cover u)) (T : OpenClosedCut (Spec (.of R)))
      (f : Spec (.of R) ⟶ Z.obj) [IsSeparated f] [LocallyOfFinitePresentation f] [QuasiCompact f]
      (j : CompactificationOf (Over.mk f))
      (labels : ∀ z : U, OriginalSignedFibreLabel r u T A z.val f (point z))
      (tors : ∀ d, isTorsionPlus.{0,0} (characterOrder ι ψ) (Spec (.of R))
        ((DerivedCategory.Plus.singleFunctor _ 0).obj ((selectedOrderDiagram r u T ι ψ et).obj d)))
      (lisse : ∀ d, isFiniteLocallyConstantAbelianSheaf.{0,1,1} (SmallEtale.topology B Z.obj Z.property)
        ((sheafCompose (SmallEtale.topology B Z.obj Z.property)
          (forget₂ (ModuleCat.{1} (characterOrder ι ψ)) AddCommGrpCat.{1})).obj
            ((selectedOrderCohomology r u T ι ψ et B Z f j i).obj d)))
      (comparison : ∀ z : U, Nonempty (selectedOrderFibreModule r u T ι ψ et B Z f j i ⟨Alg k, point z⟩ ≅
        (ModuleCat.uliftFunctor.{1,0} Coeff).obj (originalPhaseCompactModule A size odd ι ψ z.val i))) :
      ConstructibleSignedCompactLissity ι ψ A i U

theorem ConstructibleSignedCompactLissity.constantRanks {p n : ℕ} {A : Phase k p n}
    {i : ℕ} {U : Set (Vec (Alg k) p)} (h : ConstructibleSignedCompactLissity ι ψ A i U)
    (seed : EtaleData) (x y : U) :
    ((seed.withBettiGraphRanks ι).withGeometricRanks ι).rank A ψ x.val i =
      ((seed.withBettiGraphRanks ι).withGeometricRanks ι).rank A ψ y.val i := by
  cases h with
  | ofSelectedTower size odd B Z a imm point coords image R r u unit et T f j labels tors lisse comparison =>
    have each (z : U) : ((seed.withBettiGraphRanks ι).withGeometricRanks ι).rank A ψ z.val i =
        Module.finrank Coeff (selectedOrderFibreModule r u T ι ψ et B Z f j i ⟨Alg k, point z⟩) :=
      (originalPhaseCompactModule_finrank A size odd ι ψ z.val i seed).symm.trans
        (ULift.moduleEquiv.finrank_eq.symm.trans (comparison z).some.toLinearEquiv.finrank_eq.symm)
    exact (each x).trans ((selectedOrderFibreModule_rank_eq r u T ι ψ et B Z f j i tors lisse _ _).trans (each y).symm)

end DimensionGrowth.Fourier
