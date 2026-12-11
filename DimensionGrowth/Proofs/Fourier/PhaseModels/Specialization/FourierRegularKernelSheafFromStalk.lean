/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierRegularDeckStalk
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierRegularKernelWeightCriterion
import all DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierResidualStalkNaturality
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierPolynomialSwan
import all DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierRegularCoinducedWeights

/-! Geometric equivariance and the sheaf comparison for a deck kernel whose
geometric stalk is identified with the coinduced line in sheet coordinates. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped IntermediateField
namespace DimensionGrowth.Fourier
open EtaleCompactSections EllipticArtinSchreier ArtinSchreierInfinity
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
/-- Coordinates for an embedded vector space, at the two distinct module
universes of the coinduced line and its geometric stalk. -/
@[expose] def KernelStalkCoordinates {R A X Ambient T : Type*} [Field R]
    [AddCommGroup A] [Module R A] [AddCommGroup X] [Module R X] [AddCommGroup Ambient] [Module R Ambient]
    (inc : X →ₗ[R] Ambient) (read : Ambient ≃ₗ[R] (T → R)) (weight : A → (T → R)) :=
  { b : A ≃ₗ[R] X // ∀ a, read (inc (b a)) = weight a }

/-- Sheetwise equivariance detects equivariance through an injective stalk inclusion. -/
private theorem equivariantFromCoordinates {A X Ambient T R : Type*}
    (basis : A → X) (inc : X → Ambient) (read : Ambient → T → R) (weights : A → T → R)
    (ic : Function.Injective inc) (ir : Function.Injective read) (coord : ∀ v, read (inc (basis v)) = weights v)
    (g : Equiv.Perm T) (sa : A → A) (sx : X → X) (sy : Ambient → Ambient)
    (wa : ∀ v t, weights (sa v) (g t) = weights v t)
    (wy : ∀ v t, read (sy v) (g t) = read v t)
    (nat : ∀ v, sy (inc v) = inc (sx v)) (v : A) : basis (sa v) = sx (basis v) := by
  apply ic
  apply ir
  funext t
  obtain ⟨u,rfl⟩ := g.surjective t
  exact (congrFun (coord (sa v)) _).trans ((wa v u).trans ((congrFun (coord v) u).symm.trans
    ((wy (inc (basis v)) u).symm.trans (congrArg (fun z ↦ read z (g u)) (nat (basis v))))))

section Realization
variable {F₀ S : Type} [Field F₀] [Field S] [Finite S] [CharP S 2]
  {U₀ : Scheme.{0}} [IrreducibleSpace U₀] (j : U₀ ⟶ binaryProjectiveLine F₀) [IsOpenImmersion j]
  {V I' : Type} [AddCommGroup V] [Module S V] (rep : Representation S (GeometricGroup F₀) V)
local notation "point" => curveGeometricGenericPoint F₀ j
local notation "stalk" => (Scheme.pointSmallEtale (point).hom).sheafFiber (A := ModuleCat.{0} S)
local notation "closure" => AlgebraicClosure (RatFunc F₀)
local notation "res₀" a:arg => AlgEquiv.restrictNormal a (GenericPoint F₀)
local notation "src₀" a:arg => Scheme.Spec.mapIso (RingEquiv.toCommRingCatIso (AlgEquiv.toRingEquiv a)).op
local notation "act₀" a:arg => smallEtalePointHom U₀
  (⟨(src₀ a).hom,sourceAut_fixesCurveGenericPoint F₀ j a⟩ : GeometricPoint.Hom (point) (point))

/-- A mono of original sheaves whose geometric sections are identified in
permuted sheet coordinates produces the prescribed generic representation. -/
def kernelSystemFromSheetCoordinates
    {F Y : Sheaf U₀.smallEtaleTopology (ModuleCat.{0} S)} (i : F ⟶ Y) [Mono i]
    (lisse : ftlcProperty U₀ S (liftedResidualSystem F))
    (read : (stalk).obj Y ≃ₗ[S] (I' → S)) (weight : V → I' → S)
    (model : KernelStalkCoordinates ((stalk).map i).hom read weight)
    (perm : GeometricGroup F₀ → Equiv.Perm I')
    (repr : ∀ σ v t, weight (rep σ v) (perm σ t) = weight v t)
    (action : ∀ (τ : Gal((closure)/(RatFunc F₀))) v t,
      read ((act₀ τ).sheafFiber.app Y v) (perm (res₀ τ) t) = read v t) :
    { A : GenericCurveLocalSystem F₀ j rep // A.F = F } := by
  refine ⟨genericCurveSystemOfStalk F₀ j F lisse rep model.val ?_,rfl⟩
  intro τ v
  let σ := res₀ τ
  refine @equivariantFromCoordinates V ((stalk).obj F) ((stalk).obj Y) I' S
    model.val ((stalk).map i) read weight ((ModuleCat.mono_iff_injective _).mp inferInstance)
    read.injective model.property (perm σ) (rep σ) ((act₀ τ).sheafFiber.app F)
    ((act₀ τ).sheafFiber.app Y) (repr σ) (action τ) ?_ v
  intro z
  exact ConcreteCategory.congr_hom ((act₀ τ).sheafFiber.naturality i) z

end Realization

variable {E : EtaleData} {k : Type} [Field k] [Fintype k] {P : Finset (Point (Alg k) 2)}
  {T : E.curveSystem k P} {Q : CurveReduction E T} (D : DescendedCurveCohomology Q)
  (C : CommonConductorCover Q) (B : SubgroupPermutationCover D C ⊥)
local notation "U" => (coordinatePuncturedLine (Alg k) P).toScheme
local notation "V₀" => (⟨Over.mk B.cover.hom, inferInstanceAs (Etale B.cover.hom)⟩ : (U).Etale)
local notation "η" => curveGeometricGenericPoint (Alg k) D.u
local notation "pt" => Scheme.pointSmallEtale (η).hom
local notation "sh" => (finiteEtaleFiberFunctor (η)).obj B.cover
local notation "G" => Gal(C.N/RatFunc (Alg k))
variable (S : Type) [Field S] (H : Subgroup (C.N ≃ₐ[RatFunc (Alg k)] C.N)) (χ : H →* Sˣ)
namespace SubgroupPermutationCover
local notation "oa" => regularOpenAction D C B
local notation "aut" g:arg => (Aut.unitsEndEquivAut B.cover) ((oa).toHomUnits g)
local notation "d" g:arg => (finiteEtaleToEtale (U)).mapIso (aut g).asIso
local notation "M" => ModuleCat.{0} S
local notation "L" => (constantSheaf B.cover.left.smallEtaleTopology (M)).obj (ModuleCat.of S S)
local notation "Y" => (show Sheaf (U).smallEtaleTopology (M) from (etaleModuleDirectImage B.cover.hom S).obj (L))
local notation "deck" g:arg => (show (Y) ⟶ (Y) from schemeConstantDeck (V₀) S (coverDeckSchemeIso (V₀) (d g)) (MorphismProperty.Over.w (d g).hom))
local notation "st" => (pt).sheafFiber (A := M)
local notation "e" => regularDirectStalk S D C B
local notation "coind" => Representation.coindV H.subtype (characterLine χ)
local notation "hDiff" h:arg => (show (Y) ⟶ (Y) from deck (h : G)) - (χ h : S) • 𝟙 (Y)
local notation "K" h:arg => kernel (hDiff h)
local instance kernelSheafModelFinite : IsFinite B.cover.hom := B.cover.prop.1
local instance kernelSheafModelEtale : Etale B.cover.hom := B.cover.prop.2
/-- The exact stalk inclusion and the sheet coordinates of the coinduced
vectors appearing in the character kernel. -/
@[expose] def RegularWeightStalkModel (h : H) :=
  KernelStalkCoordinates (R := S) (A := coind) (X := (st).obj (K h))
    (Ambient := (st).obj (Y)) (T := sh)
    ((st).map (kernel.ι (hDiff h))).hom (e) (fun a ↦ (coinducedRegularWeightEquiv D C B H χ a).val)

local notation "res" => AlgEquiv.restrictNormalHom (F := RatFunc (Alg k)) (K₁ := GenericPoint (Alg k)) C.N
local notation "ρ" => (Representation.coind H.subtype (characterLine χ)).comp (res)
local notation "π" => curveGenericMonodromy (Alg k) D.u

private def coinducedWeightKernelRealization [Finite S] [CharP S 2]
    (h : H) (m : RegularWeightStalkModel D C B S H χ h) :
    { F : GenericCurveLocalSystem (Alg k) D.u (ρ) // F.F = (K h) } := by
  let q := hDiff h
  let u := coinducedRegularWeightEquiv D C B H χ
  have l := finiteEtaleConstantDirect_lisse («U» := U) S B.cover.hom
  refine kernelSystemFromSheetCoordinates D.u (ρ) (kernel.ι q) (liftedLisse_kernel S q l l) (e)
    (fun z ↦ (u z).val) m (fun σ ↦ MulAction.toPerm ((π) σ)) ?_ (regularDirectStalk_monodromy S D C B)
  intro σ z t
  let g := (π) σ
  exact (coinducedRegularWeightEquiv_monodromy D C B H χ σ z (g • t)).trans
    (congrArg (u z).val (inv_smul_smul g t))

/-- The given sheet model realizes the coinduced generic representation on the actual deck kernel. -/
def coinducedWeightKernelSystemOfStalkModel [Finite S] [CharP S 2] (h : H)
    (m : RegularWeightStalkModel D C B S H χ h) : GenericCurveLocalSystem (Alg k) D.u (ρ) :=
  (coinducedWeightKernelRealization D C B S H χ h m).val

/-- Any realization of the coinduced absolute generic representation on the
original punctured line is isomorphic to the same cyclic deck kernel. -/
def coinducedWeightKernelIsoOfStalkModel [Finite S] [CharP S 2] (h : H) (m : RegularWeightStalkModel D C B S H χ h)
    (A : GenericCurveLocalSystem (Alg k) D.u (ρ)) : A.F ≅ (K h) :=
  let F := coinducedWeightKernelRealization D C B S H χ h m
  (A.nonempty_iso F.val).some ≪≫ eqToIso F.property

end SubgroupPermutationCover
end DimensionGrowth.Fourier
