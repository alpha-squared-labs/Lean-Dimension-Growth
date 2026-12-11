/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Construction.KatzPencilBoundaryVanishing
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.OpenClosedTriangle
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExtensionByZero.ModuleRestrictionInverseImage

/-! Excision for the nontrivial finite-order character identifies the
compact complex of the original affine phase with that of the full pencil. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.EtaleCohomology Stacks.ArtinSchreier
namespace DimensionGrowth.Katz.ProjectivePencil
open BettiPhaseGraph EllipticArtinSchreier
attribute [local instance] HasDerivedCategory.standard etaleModuleInverseImage_preservesFiniteLimits
  etaleModuleInverseImage_preservesFiniteColimits
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k K : Type} [Field k] [Fintype k] [Field K] [Algebra k K] {n : ℕ}
    (Q F : Poly K (n+1)) (v : Vec K n) (hq : Q.IsHomogeneous 2) (hf : F.IsHomogeneous 3)
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (m : ℕ) (odd : ringChar k ≠ 2) (nt : ψ ≠ 1)
    (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
local notation "P" => quadricCubic Q F v hq hf
local notation "jU" => affineChartOpenImmersion Q F v hq hf
local notation "iZ" => (P).boundaryInclusion
local notation "u" => Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap k K)))
local notation "g" => (P).projection ≫ Spec.algebraMap K (Polynomial K)
local notation "phase" => Spec.map (CommRingCat.ofHom ((Ideal.Quotient.mk (affineChartIdeal Q F)).comp
  (Polynomial.eval₂RingHom MvPolynomial.C (linForm v))))
local notation "Rₘ" => characterOrderLevel ι ψ m
local notation "AS" => affineLineArtinSchreierSheaf k (Rₘ) (orderTraceCharacterLevel ι ψ k m) B o
local notation "pb" f:arg => etaleModuleInverseImage.{0,0} (Rₘ) f
local notation "sg" => DerivedCategory.Plus.singleFunctor _ 0
local notation "shr" f:arg j:arg => derivedLowerShriek.{0,0} f j (Rₘ)
local notation "pr" => Marmon.fibreBaseProjection (S := Polynomial K) (P).baseForms (P).baseDegrees (P).baseForms_homogeneous
local notation "base" => Marmon.projectiveProjection K (P).baseForms (P).baseDegrees (P).baseForms_homogeneous

include odd nt in
theorem affineChartPhase_compactExcision (M : CompactificationOf (Over.mk (g))) :
    Nonempty ((shr ((jU) ≫ (g)) (M.restrictOpen (jU))).obj ((sg).obj ((pb ((phase) ≫ (u))).obj (AS))) ≅
      (shr (g) M).obj ((sg).obj ((pb ((P).projection ≫ (u))).obj (AS)))) := by
  let C := (pb ((P).projection ≫ (u))).obj (AS)
  have rangeEq : Set.range (jU).base = (Set.range (iZ).base)ᶜ := by
    rw [quadricCubic_boundary_range,compl_compl]
  obtain ⟨a,b,c,h⟩ := exists_distTriang_derivedLowerShriek_openClosed_plus (Rₘ) M (jU) (iZ) rangeEq ((sg).obj C)
  have eq : (pr) ≫ (base) = (iZ) ≫ (g) := (P).boundary_isPullback.w.trans (Category.assoc ..)
  let j := (IsCofiltered.nonempty (C := CompactificationOf (Over.mk (affineLineStructureMap k)))).some
  have van := boundaryPhase_compact_zero (P) ι ψ m odd nt B o j
  rw [eq] at van
  let Z := (shr ((iZ) ≫ (g)) (M.restrictClosed (iZ)))
  let e := (Stacks.DerivedFunctor.exactMapDerivedCategoryPlusSingle (pb (iZ)) 0).app C
  let closed := ((etaleModuleInverseImageCompIso (Rₘ) (iZ) ((P).projection ≫ (u))).app (AS)).symm ≪≫
    eqToIso (congrArg (fun f ↦ (pb f).obj (AS)) (Category.assoc (iZ) (P).projection (u)).symm)
  have : IsIso a := (Pretriangulated.Triangle.isZero₃_iff_isIso₁ _ h).mp
    ((van (M.restrictClosed (iZ))).of_iso (Z.mapIso (e ≪≫ (sg).mapIso closed)))
  let openComp := (etaleModuleInverseImageCompIso (Rₘ) (jU) ((P).projection ≫ (u))).app (AS)
  let eqPhase : (phase) ≫ (u) = (jU) ≫ (P).projection ≫ (u) := by
    rw [← Category.assoc,affineChartOpenImmersion_phase]
  let openIso := eqToIso (congrArg (fun f ↦ (pb f).obj (AS)) eqPhase) ≪≫ openComp ≪≫
    (etaleModuleInverseImageRestrictionIso (Rₘ) (jU)).app C
  let O := etaleModuleRestriction.{0,0} (Rₘ) (jU)
  exact ⟨(shr ((jU) ≫ (g)) (M.restrictOpen (jU))).mapIso
    ((sg).mapIso openIso ≪≫ ((Stacks.DerivedFunctor.exactMapDerivedCategoryPlusSingle O 0).app C).symm) ≪≫ asIso a⟩

end DimensionGrowth.Katz.ProjectivePencil
