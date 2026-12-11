/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.AffineSpaces.FourierAffineLineRamifiedPermutation
public import DimensionGrowth.Proofs.Fourier.GeometricModels.AffineSpaces.FourierAffineClosedSupport

/-! Affine-line vanishing for the coefficient and Ext universes of
Stacks 0A54. Only the restriction on a principal open is specified. -/

public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth
open EtaleCompactSections EtaleSiteComparison
open scoped EtaleCompactSections.BoundaryCoefficients
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {K : Type} [Field K] [IsAlgClosed K] (D : Polynomial K) (nz : D ≠ 0)
local notation "B" => Spec (.of (Polynomial K))
local notation "j" => parameterInclusion D
local notation "Ab₁" => AddCommGrpCat.{1}
local notation "res" => Stacks.EtaleCohomology.etaleRestriction.{0,0} (j)
local notation "ext₁" => Stacks.EtaleCohomology.extensionByZero.{0,0} (j)
local notation "lift₁" => sheafCompose (parameterOpen D).smallEtaleTopology AddCommGrpCat.uliftFunctor.{1,0}

include nz in
/-- Excision for every abelian sheaf across the roots of a nonzero
polynomial, with no bound on the sizes of its boundary stalks. -/
theorem fourierAffineLine_principalCounit (F : Sheaf (B).smallEtaleTopology Ab₁) (d : ℕ) :
    Function.Bijective (Sheaf.H.map ((Stacks.EtaleCohomology.extensionByZeroAdj.{0,0} (j)).counit.app F) (d+2)) := by
  let I : Ideal (Polynomial K) := Ideal.span {D}
  let i := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  have : IsClosedImmersion i := IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have : Module.Finite K (Polynomial K ⧸ I) := Module.Finite.of_basis (AdjoinRoot.powerBasisAux nz)
  let f := Spec.algebraMap K (Polynomial K ⧸ I)
  have : IsFinite f := (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  apply fourierFiniteSupport_counitBijective i (j) _ f F d
  change Set.range (PrimeSpectrum.comap (algebraMap (Polynomial K) (Localization.Away D))) =
    (Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk I)))ᶜ
  rw [PrimeSpectrum.localization_away_comap_range (Localization.Away D) D,PrimeSpectrum.basicOpen_eq_zeroLocus_compl,
    range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective,Ideal.mk_ker]
  exact congrArg (fun Z : Set (PrimeSpectrum (Polynomial K)) ↦ Zᶜ)
    (PrimeSpectrum.zeroLocus_span ({D} : Set (Polynomial K))).symm

variable [NeZero (2 : K)] {V : Scheme.{0}} [IsIntegral V]
    (h : V ⟶ parameterOpen D) [IsFinite h] [Etale h]
local notation "Λ" a:arg => ZMod (2^a)
local notation "permCoeff" V:arg h:arg a:arg => (etaleModuleDirectImage h (Λ a)).obj
  ((constantSheaf (Scheme.smallEtaleTopology V) (ModuleCat.{0} (Λ a))).obj (ModuleCat.of (Λ a) (Λ a)))

include nz in
/-- The affine dimension bound holds for an arbitrary large abelian
sheaf whose restriction to the discriminant open is the indicated
binary permutation sheaf. -/
theorem fourierAffineLine_largePermutationHigher (F : Sheaf (B).smallEtaleTopology Ab₁)
    (a : ℕ) (perm : (res).obj F ≅ (lift₁).obj (underlyingAbelian (permCoeff V h a))) (d : ℕ) :
    Subsingleton (Sheaf.H.{1} F (d+2)) := by
  let G := (extensionByZero (j) (Λ a)).obj (permCoeff V h a)
  have := localizationUnitIso (j) (permCoeff V h a)
  let onOpen := (asIso ((extensionByZeroAdjunction (j)).unit.app (permCoeff V h a))).symm
  have van := fourierAffineLine_densePermutationHigher D nz h a G onOpen d
  let H := Sheaf.functorH.{1} (B).smallEtaleTopology (d+2)
  let u := (ext₁).mapIso perm ≪≫ (coefficientLiftStacksExtensionByZero (j) (Λ a)).app (permCoeff V h a)
  let iso := (AddEquiv.ofBijective _ (fourierAffineLine_principalCounit D nz F d)).symm.trans
    ((H.mapIso u).addCommGroupIsoToAddEquiv.trans (smallEtaleClassLift (underlyingAbelian G) (d+2)).symm)
  exact ⟨fun x y ↦ iso.injective (van.elim _ _)⟩

/-- Subobject inclusion with cyclic permutation quotient on this open.
Different quotients may have different finite covers and precisions. -/
def FourierCurvePermutationStep (Q : Sheaf (parameterOpen D).smallEtaleTopology Ab₁) :
    SetRel (Subobject Q) (Subobject Q) :=
  {pair | ∃ le : pair.1 ≤ pair.2, ∃ (V : Scheme.{0}) (_ : IsIntegral V)
    (h : V ⟶ parameterOpen D) (_ : IsFinite h) (_ : Etale h) (a : ℕ),
    Nonempty (cokernel (pair.1.ofLE pair.2 le) ≅ (lift₁).obj (underlyingAbelian (permCoeff V h a)))}

/-- Exact functors carry a finite filtration with acyclic graded pieces
to an object with zero cohomology in the specified degree. -/
theorem fourierRelSeries_cohomology {C : Type*} [Category* C] [Abelian C] {Q : C}
    {S : Scheme.{0}} (E : C ⥤ Sheaf S.smallEtaleTopology Ab₁)
    [E.PreservesZeroMorphisms] [PreservesFiniteLimits E] [PreservesFiniteColimits E]
    {R : SetRel (Subobject Q) (Subobject Q)} (s : RelSeries R) (q : ℕ)
    (graded : ∀ {a b}, (a,b) ∈ R → ∃ le : a ≤ b,
      Subsingleton (Sheaf.H.{1} (E.obj (cokernel (a.ofLE b le))) q))
    (head : IsZero (Subobject.underlying.obj s.head)) :
    Subsingleton (Sheaf.H.{1} (E.obj (Subobject.underlying.obj s.last)) q) := by
  induction s using RelSeries.inductionOn' with
  | singleton x =>
    exact AddCommGrpCat.isZero_iff_subsingleton.mp
      ((E ⋙ Sheaf.functorH.{1,1,0,1} S.smallEtaleTopology q).map_isZero head)
  | snoc s x step ih =>
    obtain ⟨le,cok⟩ := graded step
    let seq := (TauCeti.cokernelSequence_shortExact (s.last.ofLE x le)).map_of_exact E
    have prev := ih head
    rw [RelSeries.last_snoc]
    apply subsingleton_of_forall_eq 0
    intro z
    obtain ⟨y,hy⟩ := Sheaf.H.longSequence_exact₂ seq (n := q) z (cok.elim _ 0)
    exact hy.symm.trans ((congrArg _ (prev.elim y 0)).trans (map_zero _))

include nz in
/-- A finite filtration and retraction are required only on the open.
This applies also when the graded extensions do not split there. -/
theorem fourierAffineLine_filteredPermutationHigher (F : Sheaf (B).smallEtaleTopology Ab₁)
    (Q : Sheaf (parameterOpen D).smallEtaleTopology Ab₁) (r : Retract ((res).obj F) Q)
    (series : RelSeries (FourierCurvePermutationStep D Q))
    (head : IsZero (Subobject.underlying.obj series.head)) (last : IsIso series.last.arrow) (d : ℕ) :
    Subsingleton (Sheaf.H.{1} F (d+2)) := by
  let H := Sheaf.functorH.{1} (B).smallEtaleTopology (d+2)
  let A := (ext₁) ⋙ H
  have leftExact := Stacks.EtaleCohomology.extensionByZero_exact.{0,0} (j)
  have small := fourierRelSeries_cohomology (ext₁) series (d+2) (fun step ↦ by
    obtain ⟨le,V,int,h,fin,et,a,⟨eq⟩⟩ := step
    let P₀ := (lift₁).obj (underlyingAbelian (permCoeff V h a))
    have := Stacks.EtaleCohomology.isIso_extensionByZeroAdj_unit.{0,0} (j)
    let unitIso := asIso ((Stacks.EtaleCohomology.extensionByZeroAdj.{0,0} (j)).unit.app P₀)
    have van := fourierAffineLine_largePermutationHigher D nz h ((ext₁).obj P₀) a unitIso.symm d
    let cmp := (A.mapIso eq).addCommGroupIsoToAddEquiv
    exact ⟨le, ⟨fun y z ↦ cmp.injective (van.elim _ _)⟩⟩) head
  let endIso := (A.mapIso (asIso series.last.arrow)).addCommGroupIsoToAddEquiv
  have van : Subsingleton (A.obj Q) := ⟨fun x y ↦ endIso.symm.injective (small.elim _ _)⟩
  let retract := r.map A
  have mon : Function.Injective retract.i := (AddCommGrpCat.mono_iff_injective _).mp (mono_of_mono_fac retract.retract)
  let cmp := (AddEquiv.ofBijective _ (fourierAffineLine_principalCounit D nz F d)).symm
  exact ⟨fun x y ↦ cmp.injective (mon (van.elim _ _))⟩

end DimensionGrowth
