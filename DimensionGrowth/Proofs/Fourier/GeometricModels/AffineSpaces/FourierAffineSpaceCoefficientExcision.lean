/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.AffineSpaces.FourierAffineSpacePrimeCoefficients
public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierBoundaryCurveLocalization
public import DimensionGrowth.Proofs.Fourier.PhaseModels.PolynomialFamilies.FourierSmoothTopCutLinear

/-! Excision at every finite coefficient level from a single exponent on
standard affine space. The compactification and all coefficient actions
are those of the original finite-field phase. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
namespace DimensionGrowth
open EtaleCompactSections
open scoped EtaleCompactSections.BoundaryCoefficients
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {R K : Type} [CommRing R] [Field K]
local notation "M" => ModuleCat.{0} R
local notation "Ab" => AddCommGrpCat.{1}

/-- Transfer a bound on annihilated abelian sheaves to the original module coefficients. -/
theorem fourierModuleCohomology_zero_of_annihilator {X : Scheme.{0}} (F : Sheaf X.smallEtaleTopology M)
    {m d q : ℕ} (bound : FourierAnnihilatorBound X m d) (ann : m • 𝟙 F=0) (high : d<q) :
    Subsingleton (Sheaf.H.{0} (underlyingAbelian F) q) := by
  let A := sheafCompose X.smallEtaleTopology (forget₂ M AddCommGrpCat.{0})
  let L := sheafCompose X.smallEtaleTopology AddCommGrpCat.uliftFunctor.{1,0}
  have : A.Additive := A.additive_of_preserves_binary_products
  have : L.Additive := L.additive_of_preserves_binary_products
  have := bound (L.obj (A.obj F)) (coefficientAnnihilator_map L (coefficientAnnihilator_map A ann)) q high
  exact (EtaleSiteComparison.smallEtaleClassLift (underlyingAbelian F) q).injective.subsingleton

/-- Removing the exact boundary of dimension at most d induces an
isomorphism of the original coefficient modules in degrees at least 2d+2. -/
def fourierCompactModule_exciseOfAffineAnnihilator {U V Z X : Scheme.{0}}
    (u : U ⟶ V) [IsOpenImmersion u] (j : V ⟶ X) [IsOpenImmersion j]
    (i : Z ⟶ V) [IsClosedImmersion i] (f : X ⟶ Spec (.of K)) [IsProper f]
    (outside : Set.range i=(Set.range u)ᶜ) (m d : ℕ) (dim : topologicalKrullDim Z ≤ d)
    (space : FourierAnnihilatorBound (Spec (.of (MvPolynomial (Fin d) K))) m d)
    (F : Sheaf V.smallEtaleTopology M) (a : ℕ) (ann : m^a • 𝟙 F=0) (q : ℕ) (high : 2*d<q) :
    (fourierCompactModuleFunctor j R (q+1)).obj F ≅
      (fourierCompactModuleFunctor (u ≫ j) R (q+1)).obj ((arithmeticPullback u M).obj F) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian X := {}
  have : TopologicalSpace.NoetherianSpace V := j.isOpenEmbedding.isInducing.noetherianSpace
  have : TopologicalSpace.NoetherianSpace Z := i.isClosedEmbedding.isInducing.noetherianSpace
  let h := i ≫ j
  let π := h.imageι ≫ f
  have : CompactSpace h.image := QuasiCompact.compactSpace_of_compactSpace π
  have : IsLocallyNoetherian h.image := LocallyOfFiniteType.isLocallyNoetherian π
  have : IsNoetherian h.image := {}
  have bound := fourierAnnihilatorBound_of_oneAffineSpace m d space π
    ((compactBoundaryClosure_dimension i j f).trans_le dim) a
  let D := arithmeticPullback i M
  let J := extensionByZero h.toImage R
  have : D.Additive := D.additive_of_preserves_binary_products
  have : J.IsLeftAdjoint := (extensionByZeroAdjunction h.toImage).isLeftAdjoint
  have : PreservesBinaryBiproducts J := preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  have : J.Additive := Functor.additive_of_preservesBinaryBiproducts _
  have ez := coefficientAnnihilator_map J (coefficientAnnihilator_map D ann)
  let L := openLocalization (u ≫ j) ((extensionByZero j R).obj F)
  let v := (fourierModuleCohomologyFunctor X R (q+1)).map L.f
  have bij : Function.Bijective v := by
    apply interiorBoundary_localizationBijective_ofCompact u j i outside F q
    intro w hw
    rcases hw with (rfl|hw)
    · exact fourierModuleCohomology_zero_of_annihilator _ bound ez high
    · have eq : w=q+1 := hw
      exact fourierModuleCohomology_zero_of_annihilator _ bound ez (by omega)
  exact (LinearEquiv.ofBijective v.hom bij).toModuleIso.symm ≪≫
    (fourierCompactModuleFunctor (u ≫ j) R (q+1)).mapIso (sharedOpen_restrictExtension u j F)

variable {k : Type} [Field k] [Fintype k] {n e N : ℕ} {S : Set (Vec (Alg k) n)}
    {P : Poly (Alg k) n} (dim : affineDim S=↑(e+1))
local notation "κ" => Alg k
local notation "I" => {C | topComponent S C (e+1)}
local notation "V" => Spec (.of (fourierComponentRing S))

/-- Restriction to the union of the marked charts at an arbitrary finite
coefficient level, as an isomorphism over the original coefficient ring. -/
def fourierMarkedUnion_ofAffineAnnihilator
    (y : I → Fin (e+1) → Poly (κ) n) (t : I → Fin (e+1)) (g : I → Poly (κ) (e+1))
    (charts : ∀ C, FourierPhaseProjectionChartData S C.val P (e+1) N C.property.2.1 (y C) (t C) (g C))
    [IsOpenImmersion (Sigma.desc (fun C : I ↦ fourierChartInClosure dim C (y C) (g C)))]
    {X : Scheme.{0}} (j : (V) ⟶ X) [IsOpenImmersion j] (f : X ⟶ Spec (.of (κ))) [IsProper f]
    (m : ℕ) (space : FourierAnnihilatorBound (Spec (.of (MvPolynomial (Fin e) (κ)))) m e)
    (F : Sheaf (V).smallEtaleTopology M) (a : ℕ) (ann : m^a • 𝟙 F=0) (q : ℕ) (high : 2*e<q) :
    let o := Sigma.desc (fun C : I ↦ fourierChartInClosure dim C (y C) (g C))
    (fourierCompactModuleFunctor j R (q+1)).obj F ≅
      (fourierCompactModuleFunctor (o ≫ j) R (q+1)).obj ((arithmeticPullback o M).obj F) := by
  intro o
  let v (C : I) := fourierChartInClosure dim C (y C) (g C)
  let U := fun C : I ↦ (Arrow.mk (v C)).left
  have union : Set.range o=⋃ C,Set.range (v C) := by
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      obtain ⟨C,a,eq⟩ := (sigmaOpenCover U).exists_eq z
      change Sigma.ι U C a=z at eq
      exact Set.mem_iUnion.mpr ⟨C,a,(congrArg (fun m : U C ⟶ (V) ↦ m a)
        (Sigma.ι_comp_desc v C)).symm.trans (congrArg o eq)⟩
    · intro hx
      obtain ⟨C,a,rfl⟩ := Set.mem_iUnion.mp hx
      exact ⟨Sigma.ι U C a,congrArg (fun (z : U C ⟶ (V)) ↦ z a) (Sigma.ι_comp_desc v C)⟩
  apply Classical.choice
  obtain ⟨O,Z,i,closed,complement,dimension,parts⟩ :=
    (fourierPhaseCharts_closedBoundary dim y t g charts).openUnion
  have out : Set.range i=(Set.range o)ᶜ := by rw [complement,union,parts]
  exact ⟨fourierCompactModule_exciseOfAffineAnnihilator o j i f out m e dimension space F a ann q high⟩

end DimensionGrowth
